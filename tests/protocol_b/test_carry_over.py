"""An acceptance in the Lean lane carries over a merge of the default branch that changed nothing reviewed or built.

Offline. The fixture is a collaborator's pull request whose earlier head OLD was
decided by both reviewers on an admin's record. Its head is now HEAD: the same
diff, the same bound files and the same record, on the default branch's new tip.
"""
from contextlib import ExitStack
import copy
import http.client
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

from test_gate import (gate, FakeApp, APP_ID, HEAD, BASE, changed, comment, envelope, report, report_comment,
                       run_pipeline)
import test_contribution_checks as checks
import test_owner_lean_evidence as lean
import test_outside_runtime as outside_runtime

OLD, OLD_BASE, NEXT = 'd' * 40, '6' * 40, 'f' * 40
SRC = 'src/ZInQ/HeightBound.lean'
TEST_NAME = 'Protocol B / test review'
REFUSED = 'No acceptance was carried over to this head: '
FINDING = {'id': 'F1', 'location': SRC + ':1', 'objection': 'The bound is not proved.'}


class CarryGH(lean.OwnerGH):
    """What GitHub serves for the fixture, to the review job and to the routing job's bounded reader."""

    def __init__(self, files=None):
        super().__init__(files)
        self.comments = [lean.posted()]
        self.app = None            # the App's checks, which the routing job reads with its own token
        self.open_list = None      # the open pull requests; None means this one alone
        self.commands = []         # runs of this workflow that a command or a dispatch started
        self.requests = []
        self.headers = {}          # the bounded reader copies them and sends nothing itself

    def text(self, path, ref):
        if path == SRC:
            return 'alpha  ' if ref == BASE else 'alpha'
        return super().text(path, ref)

    def call(self, path, method='GET', data=None):
        self.requests.append((method, path))
        start, _, query = path.partition('?')
        if path.startswith('/pulls?state=open'):
            rows = [self.pr] if self.open_list is None else self.open_list
            return copy.deepcopy(rows) if path.endswith('&page=1') else []
        if path.startswith('/actions/workflows/protocol-b.yml/runs?'):
            return {'total_count': len(self.commands), 'workflow_runs': list(self.commands)}
        if path.startswith('/check-runs/') and method == 'GET':
            return copy.deepcopy(self.app.checks[int(path.rsplit('/', 1)[1])])
        if query.startswith('per_page=100&page=') and start.endswith(('/comments', '/files', '/statuses')):
            page = int(query.rsplit('=', 1)[1])
            return copy.deepcopy(self.pages(start)[(page - 1) * 100:page * 100])
        return super().call(path, method, data)


def pointer(ident):
    return comment(gate.ROUND_MARKER + '\n```json\n' + json.dumps({'check': ident}) + '\n```')


def earlier(gh, app, name=TEST_NAME, ident=5, head=OLD, families=None, **changes):
    """Save the decision of the round that decided an earlier head on the record now posted."""
    files = gh.pages('/pulls/1/files')
    reviewer = gate.Review(gh, gh.pr, files, [], {}, {}, 'instructions', 'astra', 'local mathematical')
    reviewer.reads = [{'path': SRC, 'revision': HEAD, 'start': 1, 'count': 10}]
    binding = gate.make_reuse_binding(gh, gh.pr, files, reviewer)
    digest = gate.passage_digest(sorted(gate.history_coverage(gate.history(gh, gh.pr)[0])))
    reports = {family: envelope(family, head=head, read_prerequisites_complete=True, history_digest=digest,
                                reuse_binding=copy.deepcopy(binding)) for family in families or gate.MODELS}
    provenance = gate.owner_lean_provenance({'owner_lean_evidence': gate.owner_lean_evidence(gh, gh.pr, gh.comments)})
    provenance.update(head=head, base=OLD_BASE)
    saved = {'schema': 'protocol-b-decisions/v1', 'number': 1, 'head': head, 'policy_ref': BASE, 'reports': reports,
             'review_round': {'number': 1, 'started': True, 'run': str(ident), 'attempt': '1', 'trigger': 'command'},
             'owner_lean_provenance': provenance, **changes}
    # The default branch moved while that round ran, so its check failed. It still holds both reviews.
    app.checks[ident] = {'id': ident, 'name': name, 'head_sha': head, 'status': 'completed', 'conclusion': 'failure',
                         'app': {'id': APP_ID}, 'output': {'text': json.dumps(saved)}}
    gh.comments.append(pointer(ident))
    return saved


def rewrite(app, ident, change):
    value = json.loads(app.checks[ident]['output']['text'])
    change(value)
    app.checks[ident]['output']['text'] = json.dumps(value)


def fixture(name=TEST_NAME, **changes):
    gh, app = CarryGH(), FakeApp()
    gh.app = app
    earlier(gh, app, name, **changes)
    # What follows counts only what the gate reads.
    for kept in (gh.tree_reads, gh.blob_reads, gh.permission_reads, gh.requests):
        del kept[:]
    return gh, app


def wake(gh, app, mode='test', event_name='workflow_run', event=None, provider=None, finalize=True):
    """The review job of a run that a completed run of Research checks, or the schedule, started."""
    provider = provider or Mock(side_effect=AssertionError('A carry-over calls no model'))
    event = event or ({'workflow_run': {'id': 77, 'head_sha': gh.pr['head']['sha']}} if event_name == 'workflow_run'
                      else {'schedule': '17 * * * *'})
    with patch.dict(os.environ, {'GITHUB_EVENT_NAME': event_name, 'ROUTED_PR': '1'}):
        _, _, errors, state = run_pipeline(gh, app, mode=mode, provider=provider, event=event, finalize=finalize)
    provider.assert_not_called()
    return errors, state


class Carried(unittest.TestCase):
    def refused(self, gh, app, reason, conclusion='action_required', **kwargs):
        errors, state = wake(gh, app, **kwargs)
        summary = app.final['output']['summary']
        self.assertEqual(errors, ['Protocol B review is blocked'], summary[:600])
        self.assertEqual(app.final['conclusion'], conclusion, summary[:600])
        self.assertTrue(summary.startswith(REFUSED), summary[:300])
        self.assertIn(reason, summary)
        self.assertIn('No model was called. The gate does not decide this head again by itself. '
                      'A collaborator may comment /protocol-b review.', summary)
        self.assertNotIn('carried_over', state)
        self.assertIsNone(json.loads(app.final['output']['text'])['carried_over'])
        self.assertNotIn('review_round', state)
        self.assertFalse([p for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)])
        self.assertEqual((gh.merge_requests, gh.graphql, gh.dispatches), ([], None, []))
        # Nobody asked for a review: the check holds none and lists nothing to override.
        self.assertNotIn('scope_items', state)
        self.assertNotIn('Incomplete-review items', summary)
        self.assertEqual(json.loads(app.final['output']['text'])['reports'], {})
        return state

    def test_the_acceptance_carries_over_and_the_head_merges_at_once(self):
        for event_name in ('workflow_run', 'schedule'):
            gh, app = fixture(gate.CHECK)
            gh.review_check_passed()
            with self.subTest(event=event_name):
                errors, state = wake(gh, app, mode='live', event_name=event_name)
                self.assertEqual(errors, [])
                self.assertEqual(app.final['conclusion'], 'success')
                self.assertEqual(gh.merge_requests, [{'sha': HEAD, 'merge_method': 'merge'}])
                self.assertIsNone(gh.graphql)
                self.assertEqual(state['carried_over'], {'check': 5, 'head': OLD})
                notice = gate.carry_over_notice({'check': 5, 'head': OLD})
                self.assertTrue(notice.startswith('Carry-over: no model was called for this head. Both completed reviews '
                                                  'are saved in check 5, which decided head ' + OLD + '.'))
                self.assertIn("What the default branch brought in outside this pull request's diff was not reviewed here.",
                              notice)
                summary = app.final['output']['summary']
                self.assertTrue(summary.startswith(notice + '\nBoth approved reviewers accepted this revision.'), summary[:400])
                self.assertIn('an owner-attested local build, not a hosted CI run', summary)
                saved = json.loads(app.final['output']['text'])
                self.assertEqual(saved['carried_over'], {'check': 5, 'head': OLD})
                self.assertEqual(saved['review_round'], {'number': 1, 'run': '7', 'attempt': '1', 'started': False,
                                                         'trigger': 'carry-over'})
                self.assertEqual(saved['owner_lean_provenance']['head'], HEAD)
                self.assertEqual(saved['owner_lean_provenance']['comment'], 31)
                for item in saved['reports'].values():
                    self.assertEqual((item['head'], item['reused_for'], item['reuse_check']), (OLD, HEAD, 5))
                shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
                self.assertEqual(len(shown), 1)
                self.assertIn('## Review requirement met', shown[0])
                self.assertIn(notice, shown[0])
                # The placeholder check said what the run was doing.
                self.assertIn(gate.CARRY_CHECKING, app.created[0]['output']['summary'])
                # One round pointer names the new decision, so a later carry-over can find it.
                self.assertEqual([p['body'] for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)],
                                 [pointer(20)['body']])
                # The record was read at the start, at the decision, at publication and at merge
                # readiness, five tree reads each, and the changed files were compared once.
                self.assertEqual(len(gh.tree_reads), 4 * 5 + 2 * 5)

    def test_it_is_no_round_and_the_next_command_counts_as_before(self):
        gh, app = fixture()
        errors, state = wake(gh, app)
        self.assertEqual((errors, state['conclusion']), ([], 'success'))
        self.assertEqual((state['paid_rounds'], state['automatic_rounds']), (1, 0))
        with patch.dict(os.environ, {'APP_ID': str(APP_ID)}):
            spend = gate.review_spend_history(gh, app, gh.pr, TEST_NAME, BASE)
        # The carried decision counts as no round. It is a candidate like any other saved decision.
        self.assertEqual((spend['paid_rounds'], spend['automatic_rounds'], spend['overridden']), (1, 0, []))
        self.assertEqual(sorted(ident for ident, _ in spend['candidates']), [5, 20])

    def test_a_carried_decision_can_be_carried_over_again(self):
        gh, app = fixture()
        errors, state = wake(gh, app)
        self.assertEqual((errors, state['conclusion']), ([], 'success'))
        # The default branch moves again and is merged in again: the head is now NEXT.
        first = app.checks.pop(20)
        app.checks[9] = {**first, 'id': 9}
        gh.comments.append(pointer(9))
        gh.pr['head']['sha'] = NEXT
        gh.trees[NEXT] = (lean.TREE_HEAD, lean.tree())
        gh.listed = lambda files: files
        for item in gh.files:
            item['sha'] = '9' * 40
        for check in gh.check_runs:
            check['head_sha'] = NEXT
        app.final = None
        errors, state = wake(gh, app)
        self.assertEqual(errors, [], (state or {}).get('summary'))
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(state['carried_over'], {'check': 9, 'head': HEAD})
        for item in state['reports'].values():
            self.assertEqual((item['head'], item['reused_for'], item['reuse_check']), (OLD, NEXT, 9))

    def test_nothing_is_written_until_the_run_may_decide(self):
        def has_a_check(gh, app):
            app.checks[8] = {'id': 8, 'name': TEST_NAME, 'head_sha': HEAD, 'status': 'completed',
                             'conclusion': 'action_required', 'app': {'id': APP_ID}, 'output': {'text': '{}'}}

        def omits_files(gh, app):
            gh.pr['changed_files'] = 2

        def leaves_the_lane(gh, app):
            gh.files = [changed('docs/x.md')]

        def waits_for_a_check(gh, app):
            gh.check_runs[0].update(status='in_progress', conclusion=None)

        def has_a_failed_check(gh, app):
            gh.check_runs[0].update(conclusion='failure')

        for change in (has_a_check, omits_files, leaves_the_lane, waits_for_a_check, has_a_failed_check):
            gh, app = fixture()
            change(gh, app)
            with self.subTest(case=change.__name__):
                errors, state = wake(gh, app)
                self.assertEqual((errors, state, app.created, app.final), ([], None, [], None))
                self.assertEqual((gh.posts, gh.edits, gh.merge_requests), ([], [], []))
                self.assertFalse([method for method, _ in gh.requests if method != 'GET'])

    def test_a_head_is_decided_this_way_at_most_once(self):
        gh, app = fixture()
        gh.comments.append(comment('Is the bound sharp?', 'reader'))
        self.refused(gh, app, 'new discussion or an earlier finding has to be answered by a reviewer first (astra)')
        # The refusal is a review check on the head. A later wake leaves the head alone, even
        # after the reason for the refusal is gone.
        gh.comments.pop()
        refusal = copy.deepcopy(app.checks[20])
        app.created, app.final = [], None
        errors, state = wake(gh, app)
        self.assertEqual((errors, state, app.created, app.final), ([], None, [], None))
        self.assertEqual(app.checks[20], refusal)

    def test_no_override_anywhere_on_the_pull_request(self):
        applied = {'F1': {'authority': 'admin', 'reason': 'accepted', 'head': OLD}}
        scope = [{'id': 'scope-1-1-fable', 'reviewer': 'fable'}]
        for field, value in (('overrides', applied), ('scope_overrides', scope)):
            # The decision that holds the two reviews applied an override.
            gh, app = fixture(**{field: value})
            with self.subTest(where='the earlier decision', field=field):
                self.refused(gh, app, 'a decision recorded for this pull request applied an override (check 5)')
            # Another decision for the pull request did. A round pointer names it, or one of the
            # gate's report comments names its head.
            for found, locator in (('a round pointer', pointer(4)),
                                   ('a report comment', report_comment(envelope(head='c' * 40)))):
                gh, app = fixture()
                app.checks[4] = self.override_decision(field, value)
                gh.comments.append(locator)
                with self.subTest(where='another decision', found_by=found, field=field):
                    self.refused(gh, app, 'a decision recorded for this pull request applied an override (check 4)')
        # An override command on the pull request, whoever wrote it and whatever became of it.
        for user in ('owner', 'reader'):
            for head in (OLD, HEAD):
                gh, app = fixture()
                gh.comments.append(comment('/protocol-b override ' + head + ' F1 the owner accepts this', user))
                with self.subTest(user=user, head=head):
                    self.refused(gh, app, 'an override command has been posted on this pull request')

    @staticmethod
    def override_decision(field, value, head='c' * 40):
        return {'id': 4, 'name': TEST_NAME, 'head_sha': head, 'status': 'completed', 'conclusion': 'success',
                'app': {'id': APP_ID}, 'output': {'text': json.dumps({
                    'schema': 'protocol-b-decisions/v1', 'head': head, 'number': 1, 'reports': {}, field: value})}}

    def test_an_override_that_nothing_leads_to_is_seen_through_its_command_alone(self):
        # An override run posts no round pointer and no report comment. Its command is a comment.
        applied = {'F1': {'authority': 'admin', 'reason': 'accepted', 'head': 'c' * 40}}
        gh, app = fixture()
        app.checks[4] = self.override_decision('overrides', applied)
        gh.comments.append(comment('/protocol-b override ' + 'c' * 40 + ' F1 the owner accepts this', 'owner'))
        self.refused(gh, app, 'an override command has been posted on this pull request')
        # The limit the guide states: once that comment has been deleted, nothing leads to the decision.
        gh, app = fixture()
        app.checks[4] = self.override_decision('overrides', applied)
        errors, state = wake(gh, app)
        self.assertEqual((errors, state['conclusion']), ([], 'success'))

    def test_both_reviews_must_be_reusable_as_they_are(self):
        # One reviewer requested changes.
        gh, app = fixture()
        rewrite(app, 5, lambda value: value['reports']['fable'].update(
            review=report(decision='changes_requested', findings=[FINDING])))
        # The check of this run holds no review, so the open finding stays where it is: in the earlier decision.
        self.refused(gh, app, 'the completed reviews of both reviewers cannot be reused for this head as they '
                              'are. Reusable now: astra')
        self.assertNotIn('Unaddressed earlier objections', app.final['output']['summary'])
        # One review did not complete.
        gh, app = fixture()
        rewrite(app, 5, lambda value: value['reports']['fable'].update(complete=False))
        self.refused(gh, app, 'Reusable now: astra')
        # The pull request's diff is another one.
        gh, app = fixture()
        gh.files = [changed(SRC, '@@ -1 +1 @@\n-alpha  \n+beta')]
        self.refused(gh, app, 'Reusable now: none')
        # A passage that a reviewer read has changed on the default branch.
        gh, app = fixture()
        gh.text = lambda path, ref, text=gh.text: 'gamma' if path == SRC and ref == BASE else text(path, ref)
        self.refused(gh, app, 'Reusable now: none')
        # The reviews were made under another workflow file or other instructions.
        gh, app = fixture()
        rewrite(app, 5, lambda value: [item.update(policy_ref='e' * 40) for item in value['reports'].values()])
        gh.text = lambda path, ref, text=gh.text: 'another policy' if ref == 'e' * 40 else text(path, ref)
        self.refused(gh, app, 'Reusable now: none')
        # GitHub served no patch for a file, so no binding names the diff.
        gh, app = fixture()
        del gh.files[0]['patch']
        self.refused(gh, app, 'Reusable now: none')

    def test_a_run_that_does_not_accept_leaves_nothing_to_override(self):
        gh, app = fixture()
        gh.files = [changed(SRC, '@@ -1 +1 @@\n-alpha  \n+beta')]
        self.refused(gh, app, 'Reusable now: none')
        # It counts as no round.
        with patch.dict(os.environ, {'APP_ID': str(APP_ID)}):
            spend = gate.review_spend_history(gh, app, gh.pr, TEST_NAME, BASE)
        self.assertEqual((spend['paid_rounds'], spend['automatic_rounds']), (1, 0))
        # An admin's override command for this head finds no record of either reviewer to decide on.
        app.checks[19] = {**copy.deepcopy(app.checks[20]), 'id': 19}
        gh.admins.add('collaborator')
        order = comment('/protocol-b override ' + HEAD + ' scope-1-19-astra accept incomplete scope', 'collaborator')
        gh.comments.append(order)
        provider = Mock(side_effect=AssertionError('No model during override'))
        _, _, errors, after = run_pipeline(gh, app, provider=provider, event={
            'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}})
        provider.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertTrue(after['summary'].startswith('Override needs the App records for both reviewers on this head'),
                        after['summary'][:300])
        # That command's run is finalized as before. Its check records the two scope items, as the
        # same command does on a head that has no review check at all.
        self.assertEqual(sorted(item['reviewer'] for item in after['scope_items']), ['astra', 'fable'])
        bare_gh, bare_app = fixture()
        bare_gh.files = [changed(SRC, '@@ -1 +1 @@\n-alpha  \n+beta')]
        bare_gh.admins.add('collaborator')
        bare_gh.comments.append(order)
        _, _, _, bare = run_pipeline(bare_gh, bare_app, provider=provider, event={
            'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}})
        provider.assert_not_called()
        self.assertEqual(bare_app.final['conclusion'], 'failure')
        self.assertEqual([item['id'] for item in bare['scope_items']], [item['id'] for item in after['scope_items']])

    def test_a_failure_before_the_check_exists_leaves_nothing(self):
        gh, app = fixture()
        with patch.object(gate, 'carry_over_waits', side_effect=gate.RequestError({'status': 502})):
            errors, state = wake(gh, app)
        self.assertEqual(len(errors), 1)
        self.assertEqual((state, app.created, app.final), (None, [], None))
        self.assertEqual((gh.posts, gh.edits, gh.merge_requests), ([], [], []))
        # A later run can still decide.
        errors, state = wake(gh, app)
        self.assertEqual((errors, state['conclusion']), ([], 'success'))

    def test_a_run_that_holds_an_admission_record_is_decided_as_before(self):
        # The unattended lane admitted this pull request in this run, and its author has write access by now.
        original = gate.main

        def admitted_then_main():
            gate.OUT.mkdir(parents=True, exist_ok=True)
            (gate.OUT / 'outside-admission.json').write_text('{}')
            return original()

        for admitted in (True, False):
            gh, app = fixture()
            with ExitStack() as stack:
                stack.enter_context(patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run', 'ROUTED_PR': '1'}))
                if admitted:
                    stack.enter_context(patch.object(gate, 'main', side_effect=admitted_then_main))
                _, _, errors, state = run_pipeline(gh, app, provider=lean.reading,
                                                   event={'workflow_run': {'id': 77, 'head_sha': HEAD}})
            with self.subTest(admitted=admitted):
                self.assertEqual(bool(state.get('carry_over_run')), not admitted)
                self.assertEqual(gate.CARRY_CHECKING in app.created[0]['output']['summary'], not admitted)
                self.assertEqual('carried_over' in state, not admitted)

    def test_a_stop_or_a_failure_of_such_a_run_lists_no_item_either(self):
        # A stop of the lane: the record is gone.
        gh, app = fixture()
        gh.comments = [c for c in gh.comments if '/protocol-b lean-evidence' not in c['body']]
        errors, state = wake(gh, app)
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertTrue(state['summary'].startswith('Lean review awaits owner-attested build evidence for this head.'))
        self.assertNotIn('scope_items', state)
        self.assertNotIn('Incomplete-review items', app.final['output']['summary'])
        self.assertEqual(json.loads(app.final['output']['text'])['reports'], {})
        # A failure, here of a read of GitHub before finalization.
        gh, app = fixture()
        with patch.object(gate, 'owner_lean_changed_files', side_effect=gate.RequestError({'status': 502})):
            errors, state = wake(gh, app)
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertNotIn('scope_items', state)
        self.assertNotIn('Incomplete-review items', app.final['output']['summary'])
        self.assertFalse([p for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)])
        # A failure after the reviews were chosen. The failed check holds the ones chosen for
        # reuse, both or one, and lists no item for the other.
        for waiting, held in ((False, ['astra', 'fable']), (True, ['fable'])):
            gh, app = fixture()
            if waiting:
                gh.comments.append(comment('Is the bound sharp?', 'reader'))
            with patch.object(gate, 'override_command_posted', side_effect=gate.RequestError({'status': 502})):
                errors, state = wake(gh, app)
            with self.subTest(waiting=waiting):
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertNotIn('scope_items', state)
                self.assertNotIn('Incomplete-review items', app.final['output']['summary'])
                self.assertEqual(sorted(json.loads(app.final['output']['text'])['reports']), held)
                self.assertFalse([p for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)])
                self.assertEqual((gh.merge_requests, gh.graphql), ([], None))
        # Every other run lists each absent review, as before: the same stop after a review command.
        gh, app = fixture()
        gh.comments = [c for c in gh.comments if '/protocol-b lean-evidence' not in c['body']]
        user = {'login': 'collaborator', 'type': 'User'}
        _, _, errors, state = run_pipeline(gh, app, event={
            'issue': {'number': 1}, 'comment': {'id': 99, 'body': '/protocol-b review', 'user': user},
            'sender': {'login': 'collaborator'}})
        self.assertEqual(sorted(item['reviewer'] for item in state['scope_items']), ['astra', 'fable'])
        self.assertIn('\nIncomplete-review items awaiting a decision', app.final['output']['summary'])

    def test_both_reviews_come_from_one_decision(self):
        gh, app = CarryGH(), FakeApp()
        gh.app = app
        earlier(gh, app, ident=5, families=['astra'])
        earlier(gh, app, ident=6, families=['fable'])
        self.refused(gh, app, 'the two reusable reviews are saved in different decisions')

    def test_the_earlier_decision_must_be_one_the_gate_can_compare(self):
        cases = [(lambda value: value.update(number=2), 'not a completed decision of this App for this pull request'),
                 (lambda value: value.pop('number'), 'not a completed decision of this App for this pull request'),
                 (lambda value: value.pop('owner_lean_provenance'), 'used no Lean record that can be compared'),
                 (lambda value: value['owner_lean_provenance'].update(exact_sources={'rule': 'new-exact-copy/v1'}),
                  'used no Lean record that can be compared')]
        for change, reason in cases:
            gh, app = fixture()
            rewrite(app, 5, change)
            with self.subTest(reason=reason):
                self.refused(gh, app, reason)

    def test_the_record_must_be_the_one_the_earlier_decision_used(self):
        for key in gate.OWNER_LEAN_IDENTITY:
            gh, app = fixture()
            rewrite(app, 5, lambda value: value['owner_lean_provenance'].update({key: 'another'}))
            with self.subTest(key=key):
                if key in ('head', 'base'):
                    # A merge of the default branch changes exactly these two.
                    errors, state = wake(gh, app)
                    self.assertEqual((errors, state['conclusion']), ([], 'success'))
                else:
                    self.refused(gh, app, 'the Lean record, or the build inputs it names, are not the ones the earlier '
                                          'decision used')

    def test_a_newer_record_or_changed_build_inputs_end_it(self):
        # A newer admin record for the same inputs is another record, and it is new discussion too.
        gh, app = fixture()
        gh.comments.append(lean.posted(lean.record(note='posted again'), ident=32))
        self.refused(gh, app, 'new discussion or an earlier finding has to be answered by a reviewer first')
        # A bound file differs at this head: the record no longer names the head's inputs.
        gh, app = fixture()
        gh.trees = {HEAD: (lean.TREE_HEAD, lean.edited('scripts/lean/verify.sh', sha='0' * 40))}
        errors, state = wake(gh, app)
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertIn('Lean review awaits owner-attested build evidence for this head. No model was called.', state['summary'])
        self.assertIn('build inputs differ', state['summary'])
        self.assertNotIn('carried_over', state)

    def test_the_head_must_contain_the_default_branch_tip(self):
        def moved(gh):
            gh.main_sha = 'c' * 40

        def behind(gh):
            gh.comparison = {'behind_by': 1, 'merge_base_commit': {'sha': BASE}}

        for change in (moved, behind):
            gh, app = fixture(gate.CHECK)
            gh.review_check_passed()
            change(gh)
            with self.subTest(case=change.__name__):
                errors, state = wake(gh, app, mode='live')
                self.assertEqual(app.final['conclusion'], 'action_required')
                self.assertIn('Lean review awaits owner-attested build evidence for this head.', state['summary'])
                self.assertNotIn('carried_over', state)
                self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_the_record_is_read_again_at_every_later_step(self):
        steps = {1: 'before the decision is saved', 2: 'before the check is published', 3: 'at merge readiness'}
        for step in steps:
            for reason, change in lean.LATER.items():
                gh, app = fixture(gate.CHECK)
                gh.review_check_passed()
                original, readings = gate.owner_lean_recheck, []

                def recheck(*args, gh=gh, change=change, original=original, readings=readings, step=step, **kwargs):
                    readings.append(1)
                    if len(readings) == step:
                        change(gh)
                    return original(*args, **kwargs)

                with self.subTest(step=steps[step], reason=reason), \
                        patch.object(gate, 'owner_lean_recheck', side_effect=recheck):
                    errors, state = wake(gh, app, mode='live')
                    self.assertEqual(len(readings), step)
                    self.assertEqual(app.final['conclusion'], 'failure')
                    self.assertRegex(app.final['output']['summary'], 'no longer holds. .*' + reason)
                    self.assertEqual((gh.merge_requests, gh.graphql, gh.dispatches), ([], None, []))
                    # The failed check still says where its two reviews came from.
                    carried = {'check': 5, 'head': OLD}
                    self.assertEqual(json.loads(app.final['output']['text'])['carried_over'], carried)
                    shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
                    self.assertTrue(shown)
                    for body in shown:
                        self.assertIn(gate.carry_over_notice(carried), body)

    def test_a_withheld_merge_says_what_to_do_without_a_command(self):
        gh, app = fixture(gate.CHECK)
        gh.review_check_passed()
        with patch.object(gate, 'merge_readiness', return_value=(False, gh.pr, BASE)):
            errors, state = wake(gh, app, mode='live')
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(len(errors), 1)
        self.assertTrue(errors[0].endswith('is not left to deferred auto-merge. No command started this carry-over: '
                                           'comment /protocol-b review when the checks have passed.'), errors[0])
        self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_the_notice_speaks_of_the_run_that_decided(self):
        # It can stand below the reason of a later failure, so no sentence of it says what holds now.
        self.assertEqual(gate.carry_over_notice({'check': 5, 'head': OLD}),
                         'Carry-over: no model was called for this head. Both completed reviews are saved in check 5, '
                         'which decided head ' + OLD + '. This run reused them because their reuse binding held at '
                         "this head: the pull request's diff and the repository passages the reviewers read were "
                         'unchanged. The Lean record this run read was the one that decision used, and it named the '
                         "same build inputs. What the default branch brought in outside this pull request's diff was "
                         'not reviewed here.')

    def test_a_comment_posted_while_the_run_decides_ends_it(self):
        gh, app = fixture(gate.CHECK)
        gh.review_check_passed()
        original = gate.carried_acceptance

        def then_a_comment(*args, **kwargs):
            carried = original(*args, **kwargs)
            gh.comments.append(comment('Is the bound sharp?', 'reader'))
            return carried

        with patch.object(gate, 'carried_acceptance', side_effect=then_a_comment):
            errors, state = wake(gh, app, mode='live')
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertTrue(state['summary'].startswith(
            REFUSED + 'the reused reviews do not meet the review requirement for this head as it is now.'), state['summary'][:300])
        self.assertNotIn('carried_over', state)
        self.assertIsNone(json.loads(app.final['output']['text'])['carried_over'])
        self.assertEqual((gh.merge_requests, gh.graphql), ([], None))
        # This refusal too leaves no round pointer, no review and nothing to override.
        self.assertFalse([p for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)])
        self.assertNotIn('scope_items', state)
        self.assertEqual(json.loads(app.final['output']['text'])['reports'], {})

    def test_a_failure_of_the_last_readings_leaves_a_failed_check_that_holds_both_reviews(self):
        gh, app = fixture(gate.CHECK)
        gh.review_check_passed()
        with patch.object(gate, 'owner_lean_recheck', side_effect=ValueError('The record changed while this run decided')):
            errors, state = wake(gh, app, mode='live')
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertTrue(state['summary'].startswith('The record changed while this run decided'), state['summary'][:300])
        # The six conditions held, so the pointer was posted. It names a failed check.
        self.assertEqual([p['body'] for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)], [pointer(20)['body']])
        self.assertEqual(sorted(json.loads(app.final['output']['text'])['reports']), sorted(gate.MODELS))
        self.assertNotIn('scope_items', state)
        self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_a_pointer_that_cannot_be_posted_fails_the_run_before_it_accepts(self):
        gh, app = fixture(gate.CHECK)
        gh.review_check_passed()
        original = gh.call

        def call(path, method='GET', data=None):
            if method == 'POST' and str((data or {}).get('body', '')).startswith(gate.ROUND_MARKER):
                raise gate.RequestError({'status': 502})
            return original(path, method, data)

        gh.call = call
        errors, state = wake(gh, app, mode='live')
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertNotIn('carried_over', state)
        self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_an_override_command_posted_while_the_run_decides_ends_it(self):
        gh, app = fixture(gate.CHECK)
        gh.review_check_passed()
        original = gate.carried_acceptance

        def then_a_command(*args, **kwargs):
            carried = original(*args, **kwargs)
            gh.comments.append(comment('/protocol-b override ' + HEAD + ' F1 the owner accepts this', 'reader'))
            return carried

        with patch.object(gate, 'carried_acceptance', side_effect=then_a_command):
            errors, state = wake(gh, app, mode='live')
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertTrue(state['summary'].startswith(
            REFUSED + 'an override command has been posted on this pull request.'), state['summary'][:300])
        self.assertNotIn('carried_over', state)
        self.assertFalse([p for p in gh.posts if p['body'].startswith(gate.ROUND_MARKER)])
        self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_no_reviewer_is_built_even_if_the_conditions_were_passed_wrongly(self):
        gh, app = fixture()
        rewrite(app, 5, lambda value: value['reports']['fable'].update(complete=False))
        built = Mock(side_effect=AssertionError('No reviewer is built for a carry-over'))
        with patch.object(gate, 'carried_acceptance', return_value={'check': 5, 'head': OLD}), \
                patch.object(gate.Review, '__init__', built):
            errors, state = wake(gh, app)
        built.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertIn('A carry-over calls no model, and a review is missing; this run stops', state['summary'])

    def test_the_editorial_rule_is_not_used(self):
        files = [changed('src/README.md')]
        self.assertEqual(gate.classify(files, True), 'editorial')
        for carry in (False, True):
            gh, app = CarryGH(files), FakeApp()
            gh.app = app
            gh.pr['body'] = 'No mathematical content changed.'
            with self.subTest(carry=carry):
                if carry:
                    self.refused(gh, app, 'Reusable now: none')
                else:
                    # The same pull request after a review command, for comparison.
                    gh.permission = 'write'
                    command = {'issue': {'number': 1}, 'comment': comment('/protocol-b review', 'collaborator'),
                               'sender': {'login': 'collaborator'}}
                    _, _, errors, state = run_pipeline(gh, app, event=command,
                                                       provider=Mock(side_effect=AssertionError('No model')))
                    self.assertEqual((errors, state['conclusion']), ([], 'success'))
                    self.assertIn('Editorial change under the path/diff rule', state['summary'])

    def test_other_events_and_other_authors_are_decided_as_before(self):
        # A manual dispatch for the same pull request is no carry-over: it reuses both reviews as before.
        gh, app = fixture()
        provider = Mock(side_effect=AssertionError('No model'))
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_dispatch'}):
            _, _, errors, state = run_pipeline(gh, app, provider=provider, event={'inputs': {'pull_request': '1'}})
        self.assertEqual((errors, state['conclusion']), ([], 'success'))
        self.assertNotIn('carried_over', state)
        self.assertEqual(state['review_round']['trigger'], 'command')
        self.assertNotIn('Carry-over', state['summary'])
        self.assertIsNone(json.loads(app.final['output']['text'])['carried_over'])
        # A pull request event that names the pull request is no carry-over either.
        gh, app = fixture()
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run'}):
            _, _, errors, state = run_pipeline(gh, app, provider=provider)
        self.assertEqual((errors, state['conclusion']), ([], 'success'))
        self.assertNotIn('carried_over', state)
        self.assertEqual(state['review_round']['trigger'], 'automatic')
        # A review command is a command, whatever name the run's event has.
        gh, app = fixture()
        user = {'login': 'collaborator', 'type': 'User'}
        event = {'issue': {'number': 1}, 'comment': {'id': 99, 'body': '/protocol-b review', 'user': user},
                 'sender': {'login': 'collaborator'}}
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run'}):
            _, _, errors, state = run_pipeline(gh, app, provider=provider, event=event)
        self.assertEqual((errors, state['conclusion']), ([], 'success'))
        self.assertNotIn('carried_over', state)
        self.assertEqual(state['review_round']['trigger'], 'command')
        self.assertNotIn('Carry-over', state['summary'])
        # An outside contributor's pull request on a wake event takes the unattended path, as before.
        gh, app = fixture()
        gh.outside.add('author')
        errors, state = wake(gh, app)
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertIn("awaiting a collaborator's /protocol-b review or an authenticated unattended admission", state['summary'])
        self.assertNotIn('carried over', state['summary'])
        self.assertEqual(app.created[0]['output']['summary'],
                         'The review is running. Only completed acceptance can replace this blocked state.')

    def test_the_conditions_one_by_one(self):
        gh, app = fixture()
        files = gh.pages('/pulls/1/files')
        evidence = gate.owner_lean_evidence(gh, gh.pr, gh.comments)
        with patch.dict(os.environ, {'APP_ID': str(APP_ID)}):
            spend = gate.review_spend_history(gh, app, gh.pr, TEST_NAME, BASE)
            pair = gate.reusable_reports(gh, gh.pr, files, spend['candidates'], explicit_review=True, policy=BASE)

            def carried(spend=spend, pair=pair, waiting=(), evidence=evidence, name=TEST_NAME):
                return gate.carried_acceptance(gh, app, gh.pr, name, spend, pair, list(waiting), evidence)

            self.assertEqual(carried(), {'check': 5, 'head': OLD})
            for kwargs, reason in [
                    ({'spend': {**spend, 'overridden': [3, 4]}}, r'applied an override \(check 3, 4\)'),
                    ({'waiting': ['astra', 'fable']}, r'answered by a reviewer first \(astra, fable\)'),
                    ({'pair': {'astra': pair['astra']}}, 'Reusable now: astra'),
                    ({'pair': {}}, 'Reusable now: none'),
                    ({'pair': {**pair, 'fable': {**pair['fable'], 'reuse_check': 6}}}, 'saved in different decisions'),
                    ({'evidence': None}, 'are not the ones the earlier decision used'),
                    ({'evidence': {**evidence, 'record_sha256': '0' * 64}}, 'are not the ones the earlier decision used'),
                    ({'name': gate.CHECK}, 'not a completed decision of this App for this pull request')]:
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    carried(**kwargs)
            # The earlier decision is read again with the App's token, and each of its fields counts.
            for change, reason in [
                    (lambda check, value: check.update(status='in_progress'), 'not a completed decision'),
                    (lambda check, value: check.update(app={'id': 15368}), 'not a completed decision'),
                    (lambda check, value: check.update(id=6), 'not a completed decision'),
                    (lambda check, value: value.update(schema='protocol-b-outside-status/v1'), 'not a completed decision'),
                    (lambda check, value: value.update(head=HEAD), 'not a completed decision'),
                    (lambda check, value: value.update(overrides={'F1': {}}), 'the earlier decision applied an override'),
                    (lambda check, value: value.update(scope_overrides=[{'id': 'scope-1-1-fable'}]),
                     'the earlier decision applied an override')]:
                kept = copy.deepcopy(app.checks[5])
                value = json.loads(kept['output']['text'])
                change(app.checks[5], value)
                app.checks[5]['output'] = {'text': json.dumps(value)}
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    carried()
                app.checks[5] = kept
            app.checks[5]['output'] = {'text': 'not JSON'}
            with self.assertRaisesRegex(ValueError, 'not a completed decision'):
                carried()

    def test_decisions_that_applied_an_override_are_listed(self):
        gh, app = fixture()
        for ident, field in ((6, 'overrides'), (7, 'scope_overrides'), (8, 'neither')):
            app.checks[ident] = {'id': ident, 'name': TEST_NAME, 'head_sha': OLD, 'status': 'completed',
                                 'app': {'id': APP_ID}, 'output': {'text': json.dumps({
                                     'schema': 'protocol-b-decisions/v1', 'head': OLD, 'reports': {}, field: {'F1': {}}})}}
        # A check of another App, or one that names another head inside, says nothing.
        app.checks[9] = {**copy.deepcopy(app.checks[6]), 'id': 9, 'app': {'id': 15368}}
        app.checks[10] = {**copy.deepcopy(app.checks[6]), 'id': 10, 'head_sha': HEAD}
        # The gate finds a decision of an earlier head through the pointer its round left on the pull request.
        gh.comments.extend(pointer(ident) for ident in (6, 7, 8, 9, 10))
        with patch.dict(os.environ, {'APP_ID': str(APP_ID)}):
            self.assertEqual(gate.review_spend_history(gh, app, gh.pr, TEST_NAME, BASE)['overridden'], [6, 7])

    def test_an_ordinary_decision_says_that_nothing_was_carried_over(self):
        _, app, errors, state = run_pipeline()
        self.assertEqual(errors, [])
        self.assertNotIn('carried_over', state)
        self.assertIsNone(json.loads(app.final['output']['text'])['carried_over'])
        self.assertEqual(gate.carry_over_refusal('a reason.'), REFUSED + 'a reason. No model was called. The gate does '
                         'not decide this head again by itself. A collaborator may comment /protocol-b review.')


class Route(unittest.TestCase):
    """The routing job's choice. It reads, spares runs that could carry nothing over, and decides nothing."""

    def ready(self, gh, name=TEST_NAME):
        return gate.carry_over_ready(gh, copy.deepcopy(gh.pr), 'main', APP_ID, name)

    def test_the_fixture_is_ready(self):
        gh, app = fixture()
        self.assertIs(self.ready(gh), True)
        self.assertFalse([method for method, _ in gh.requests if method != 'GET'])

    def test_what_makes_a_pull_request_not_ready(self):
        def closed(gh, app):
            gh.pr['state'] = 'closed'

        def draft(gh, app):
            gh.pr['draft'] = True

        def other_base(gh, app):
            gh.pr['base']['ref'] = 'release'

        def reviewed_head(gh, app):
            gh.check_runs.append({'id': 900, 'name': TEST_NAME, 'head_sha': HEAD, 'status': 'completed',
                                  'conclusion': 'action_required', 'app': {'id': APP_ID}})

        def no_pointer(gh, app):
            gh.comments.pop()

        def pointer_by_a_person(gh, app):
            gh.comments[-1]['user'] = {'login': 'collaborator', 'type': 'User'}

        def pointer_without_a_check(gh, app):
            gh.comments[-1]['body'] = gate.ROUND_MARKER + '\n```json\n{"check": "5"}\n```'

        def only_a_lookalike_pointer(gh, app):
            # The gate's own report comment, with a number where a pointer has its check.
            gh.comments[-1]['body'] = gate.MARKER + '\n```json\n{"check": 5}\n```'

        def files_omitted(gh, app):
            gh.pr['changed_files'] = 2

        def outside_the_lane(gh, app):
            # The two reviews are bound to this very diff, and it changes nothing of the Lean project.
            gh.files = [changed('docs/x.md')]
            rewrite(app, 5, lambda value: [item['reuse_binding'].update(diff=gate.diff_identity(gh.files))
                                           for item in value['reports'].values()])

        def no_patch(gh, app):
            del gh.files[0]['patch']

        def no_patch_and_no_binding(gh, app):
            del gh.files[0]['patch']
            rewrite(app, 5, lambda value: [item.update(reuse_binding=None) for item in value['reports'].values()])

        def another_diff(gh, app):
            gh.files = [changed(SRC, '@@ -1 +1 @@\n-alpha  \n+beta')]

        def one_review_incomplete(gh, app):
            rewrite(app, 5, lambda value: value['reports']['fable'].update(complete=False))

        def one_review_missing(gh, app):
            rewrite(app, 5, lambda value: value['reports'].pop('fable'))

        def one_review_unbound(gh, app):
            rewrite(app, 5, lambda value: value['reports']['fable'].update(reuse_binding=None))

        def no_reports(gh, app):
            rewrite(app, 5, lambda value: value.update(reports=sorted(gate.MODELS)))

        def not_json(gh, app):
            app.checks[5]['output']['text'] = 'not JSON'

        def another_name(gh, app):
            app.checks[5]['name'] = gate.CHECK

        def another_app(gh, app):
            app.checks[5]['app'] = {'id': 15368}

        def a_newer_round_without_both(gh, app):
            earlier(gh, app, ident=6, families=['astra'])

        def a_check_waits(gh, app):
            gh.check_runs[0].update(status='in_progress', conclusion=None)

        def a_check_failed(gh, app):
            gh.check_runs[0].update(conclusion='failure')

        cases = (closed, draft, other_base, reviewed_head, no_pointer, pointer_by_a_person, pointer_without_a_check,
                 only_a_lookalike_pointer, files_omitted, outside_the_lane, no_patch, no_patch_and_no_binding,
                 another_diff, one_review_incomplete, one_review_missing,
                 one_review_unbound, no_reports, not_json, another_name, another_app, a_newer_round_without_both,
                 a_check_waits, a_check_failed)
        for change in cases:
            gh, app = fixture()
            change(gh, app)
            with self.subTest(case=change.__name__):
                self.assertIs(self.ready(gh), False)

    def test_a_check_of_another_app_or_name_on_the_head_does_not_count(self):
        gh, app = fixture()
        gh.check_runs.append({'id': 900, 'name': TEST_NAME, 'head_sha': HEAD, 'status': 'completed',
                              'conclusion': 'success', 'app': {'id': 15368}})
        gh.check_runs.append({'id': 901, 'name': gate.OUTSIDE_CHECK, 'head_sha': HEAD, 'status': 'completed',
                              'conclusion': 'success', 'app': {'id': APP_ID}})
        self.assertIs(self.ready(gh), True)

    def candidate(self, gh, event=None, mode='test', budget=None):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            stack.enter_context(patch.dict(os.environ, {'MODE': mode, 'TEST_PR': '1', 'GITHUB_RUN_ID': '7'}))
            stack.enter_context(patch.object(gate, 'OUT', Path(directory)))
            if budget is not None:
                stack.enter_context(patch.object(gate, 'CARRY_ROUTE_READS', budget))
            chosen = gate.carry_over_candidate(gh, 'main', event or {'workflow_run': {'id': 77, 'head_sha': HEAD}})
            route = json.loads((Path(directory) / 'carry-over-route.json').read_text()) \
                if (Path(directory) / 'carry-over-route.json').is_file() else None
        self.assertFalse([method for method, _ in gh.requests if method != 'GET'])
        return chosen, route

    def test_the_choice(self):
        gh, app = fixture()
        chosen, route = self.candidate(gh)
        self.assertEqual((chosen['number'], route), (1, {'number': 1, 'head': HEAD}))
        self.assertLessEqual(len(gh.requests), 40)
        # The hourly schedule names no head. The window reaches the same pull request.
        gh, app = fixture()
        chosen, route = self.candidate(gh, event={'schedule': '17 * * * *'})
        self.assertEqual(chosen['number'], 1)
        # In live mode the check has the required name.
        gh, app = fixture(gate.CHECK)
        self.assertEqual(self.candidate(gh, mode='live')[0]['number'], 1)
        gh, app = fixture()
        self.assertEqual(self.candidate(gh, mode='live'), (None, None))

    def test_who_and_what_is_never_chosen(self):
        def outside_author(gh):
            gh.outside.add('author')

        def a_bot(gh):
            gh.pr['user'] = {'login': 'dependabot[bot]', 'type': 'Bot'}

        def a_command_is_running(gh):
            gh.commands = [{'id': 99, 'status': 'in_progress'}]

        def a_draft(gh):
            gh.pr['draft'] = True

        def another_base(gh):
            gh.pr['base']['ref'] = 'release'

        def not_the_test_pull_request(gh):
            gh.pr['number'] = 2

        for change in (outside_author, a_bot, a_command_is_running, a_draft, another_base, not_the_test_pull_request):
            gh, app = fixture()
            change(gh)
            with self.subTest(case=change.__name__):
                self.assertEqual(self.candidate(gh), (None, None))
                # What the list of open pull requests already shows costs no read of the pull request itself.
                self.assertNotIn(('GET', '/pulls/1'), gh.requests)
                self.assertNotIn(('GET', '/pulls/2'), gh.requests)
        # This run itself is no command that is running.
        gh, app = fixture()
        gh.commands = [{'id': 7, 'status': 'in_progress'}]
        self.assertEqual(self.candidate(gh)[0]['number'], 1)

    def test_any_failure_chooses_nothing_and_ends_the_search(self):
        gh, app = fixture()
        chosen, route = self.candidate(gh, budget=12)
        self.assertIsNone(chosen)
        self.assertIn('Outside API read budget exhausted', route['error'])
        self.assertEqual(len(gh.requests), 12)
        for error in (gate.RequestError({'status': 502, 'path': '/pulls/1'}), TimeoutError('timed out'),
                      KeyError('head'), TypeError('rows'), AttributeError('get'), IndexError('page'),
                      http.client.IncompleteRead(b''), RuntimeError('anything else')):
            gh, app = fixture(gate.CHECK)
            # Two open pull requests. The completed run built the first, and reading it fails.
            other = copy.deepcopy(gh.pr)
            other.update(number=2)
            other['head']['sha'] = '2' * 40
            gh.open_list = [gh.pr, other]
            original = gh.call

            def call(path, method='GET', data=None, original=original, error=error):
                if path == '/pulls/1':
                    gh.requests.append((method, path))
                    raise error
                return original(path, method, data)

            gh.call = call
            with self.subTest(error=type(error).__name__):
                chosen, route = self.candidate(gh, mode='live')
                self.assertIsNone(chosen)
                self.assertTrue(route['error'].startswith(type(error).__name__ + ': '), route)
                # The search ended there: the second pull request was not looked at.
                self.assertIn(('GET', '/pulls/1'), gh.requests)
                self.assertNotIn(('GET', '/pulls/2'), gh.requests)
                self.assertNotIn(('GET', '/collaborators/author/permission'), gh.requests[gh.requests.index(('GET', '/pulls/1')):])

    def test_a_failure_of_the_first_search_fails_the_job_as_before(self):
        gh, app = fixture(gate.CHECK)
        never = Mock(side_effect=AssertionError('No second search after a failed first one'))
        with self.assertRaisesRegex(ValueError, 'Outside API read budget exhausted'):
            self.routed(gh, 'schedule', {'schedule': '17 * * * *'}, carry=never,
                        outside=Mock(side_effect=ValueError('Outside API read budget exhausted')))
        never.assert_not_called()

    def test_the_built_head_comes_first_and_eight_are_looked_at(self):
        gh, app = fixture()
        others = []
        for number in range(2, 22):
            other = copy.deepcopy(gh.pr)
            other.update(number=number, user={'login': 'someone', 'type': 'User'})
            other['head']['sha'] = f'{number:040x}'
            others.append(other)
        # Twenty-one open pull requests, and this one is the last.
        gh.open_list = others + [gh.pr]
        author, looked = gh.pr['user']['login'], []
        original, actual = gate.collaborator, gate.datetime.datetime

        def collaborator(client, user):
            # Each pull request the choice looks at costs one such question. The others' author has no access.
            looked.append(user['login'])
            return user['login'] != 'someone' and original(client, user)

        def at(hour, event=None):
            del looked[:]
            gh.requests.clear()
            with patch.object(gate, 'collaborator', side_effect=collaborator), \
                    patch.object(gate.datetime, 'datetime') as clock:
                clock.now.return_value = actual(2026, 12, 23, hour, tzinfo=gate.datetime.timezone.utc)
                return self.candidate(gh, event=event)[0]

        # The pull request whose head the completed run built is looked at first, whatever the hour.
        for hour in range(21):
            self.assertEqual((at(hour)['number'], looked), (1, [author]), hour)
        # Without a built head it is found only when the hour's window reaches it.
        found = [at(hour, {'schedule': '17 * * * *'}) is not None for hour in range(21)]
        self.assertTrue(any(found))
        self.assertFalse(all(found))
        # Eight are looked at and no more, also in an hour whose window does not hold the built one.
        gh.comments = [item for item in gh.comments if not item['body'].startswith(gate.ROUND_MARKER)]
        for hour in range(21):
            self.assertIsNone(at(hour), hour)
            self.assertEqual((looked[0], len(looked)), (author, 8), hour)

    def routed(self, gh, event_name, event, carry=None, outside=None):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            env = {**outside_runtime.runtime_env(directory), 'GITHUB_EVENT_NAME': event_name, 'TEST_PR': '1'}
            Path(env['GITHUB_EVENT_PATH']).write_text(json.dumps(event))
            stack.enter_context(patch.dict(os.environ, env))
            stack.enter_context(patch.object(gate, 'OUT', Path(directory)))
            stack.enter_context(patch.object(gate, 'GitHub', return_value=gh))
            if carry is not None:
                stack.enter_context(patch.object(gate, 'carry_over_candidate', carry))
            if outside is not None:
                stack.enter_context(patch.object(gate, 'outside_wake_candidate', outside))
            gate.route_request()
            return json.loads((Path(directory) / 'request-route.json').read_text())

    def test_the_routing_job_sends_it_to_the_review_job_as_a_collaborators_pull_request(self):
        for event_name, event in (('workflow_run', {'workflow_run': {'id': 77, 'head_sha': HEAD}}),
                                  ('schedule', {'schedule': '17 * * * *'})):
            gh, app = fixture(gate.CHECK)
            with self.subTest(event=event_name):
                self.assertEqual(self.routed(gh, event_name, event), {'eligible': 'true', 'outside': 'false', 'number': '1'})
                self.assertFalse([method for method, _ in gh.requests if method != 'GET'])
            # Nothing to carry over: the run ends in the routing job, as before.
            gh, app = fixture(gate.CHECK)
            gh.comments.pop()
            with self.subTest(event=event_name, pointer=False):
                self.assertEqual(self.routed(gh, event_name, event), {'eligible': 'false', 'outside': 'false', 'number': '0'})

    def test_an_outside_pull_request_that_is_due_comes_first(self):
        gh, app = fixture(gate.CHECK)
        due = copy.deepcopy(gh.pr)
        never = Mock(side_effect=AssertionError('The unattended lane chose a pull request'))
        with patch.object(gate, 'collaborator', return_value=False):
            result = self.routed(gh, 'schedule', {'schedule': '17 * * * *'}, carry=never, outside=Mock(return_value=due))
        self.assertEqual(result, {'eligible': 'true', 'outside': 'true', 'number': '1'})
        never.assert_not_called()

    def test_no_other_event_looks_for_a_carry_over(self):
        never = Mock(side_effect=AssertionError('Only a wake event looks for a carry-over'))
        for event_name, event in (('pull_request_target', {'pull_request': {'number': 1}}),
                                  ('workflow_dispatch', {'inputs': {'pull_request': '1'}}),
                                  ('issue_comment', {'issue': {'number': 1}, 'sender': {'login': 'collaborator'},
                                                     'comment': {'body': '/protocol-b review',
                                                                 'user': {'login': 'collaborator', 'type': 'User'}}})):
            gh, app = fixture(gate.CHECK)
            with self.subTest(event=event_name):
                result = self.routed(gh, event_name, event, carry=never)
                self.assertEqual(result['eligible'], 'true')
        never.assert_not_called()

    def test_the_wake_events_are_the_two_that_name_no_pull_request(self):
        self.assertEqual(gate.WAKE_EVENTS, {'workflow_run', 'schedule'})
        self.assertEqual(gate.CARRY_ROUTE_READS, 120)


class WhichRun(unittest.TestCase):
    """A run came for a carry-over when a wake event started it, it holds no admission record, and the author has write access."""

    WAKES = (('workflow_run', {'workflow_run': {'id': 77, 'head_sha': HEAD}}), ('schedule', {'schedule': '17 * * * *'}))

    def asked(self, gh, event_name, event, admission=False):
        with tempfile.TemporaryDirectory() as directory:
            if admission:
                (Path(directory) / 'outside-admission.json').write_text('{}')
            with patch.dict(os.environ, {'GITHUB_EVENT_NAME': event_name}), patch.object(gate, 'OUT', Path(directory)):
                return gate.carry_over_run(gh, event, gh.pr)

    def test_the_conditions(self):
        for event_name, event in self.WAKES:
            with self.subTest(event=event_name):
                gh, app = fixture()
                self.assertTrue(self.asked(gh, event_name, event))
                self.assertEqual(gh.permission_reads, ['author'])
                # A run of the unattended lane holds its admission record, whatever access its author has by now.
                gh, app = fixture()
                self.assertFalse(self.asked(gh, event_name, event, admission=True))
                self.assertEqual(gh.permission_reads, [])
                # An author without write access.
                gh, app = fixture()
                gh.outside.add('author')
                self.assertFalse(self.asked(gh, event_name, event))

    def test_no_other_event_and_no_event_that_carries_a_comment_or_a_pull_request(self):
        gh, app = fixture()
        user = {'login': 'collaborator', 'type': 'User'}
        said = {'issue': {'number': 1}, 'comment': {'body': '/protocol-b review', 'user': user}}
        for event_name, event in (('pull_request_target', {'pull_request': {'number': 1}}),
                                  ('workflow_dispatch', {'inputs': {'pull_request': '1'}}),
                                  ('issue_comment', said), ('workflow_run', said), ('schedule', said),
                                  ('workflow_run', {'pull_request': {'number': 1}}),
                                  ('schedule', {'pull_request': {'number': 1}})):
            with self.subTest(event=event_name, keys=sorted(event)):
                self.assertFalse(self.asked(gh, event_name, event))
        self.assertEqual(gh.permission_reads, [])


class Preparation(unittest.TestCase):
    """A pull request chosen for a carry-over passes through the preparation job, which runs no checker for it."""

    def prepare(self, gh, event_name, event, admission=False):
        with tempfile.TemporaryDirectory() as directory:
            if admission:
                (Path(directory) / 'outside-admission.json').write_text('{}')
            path = Path(directory) / 'event.json'
            path.write_text(json.dumps(event))
            env = {'MODE': 'live', 'TEST_PR': '1', 'GITHUB_EVENT_PATH': str(path), 'GITHUB_EVENT_NAME': event_name,
                   'GITHUB_REPOSITORY': 'x/y', 'GITHUB_REF': 'refs/heads/main', 'GH_TOKEN': 'fake', 'ROUTED_PR': '1'}
            with patch.dict(os.environ, env), patch.object(gate, 'OUT', Path(directory)), \
                    patch.object(gate, 'GitHub', return_value=gh), patch.object(gate.time, 'sleep'), \
                    patch.object(gate, 'outside_receipt') as receipt:
                gate.prepare_checks()
            return json.loads((Path(directory) / 'contribution-checks.json').read_text()), receipt

    WAKES = (('workflow_run', {'workflow_run': {'id': 77, 'head_sha': HEAD}}), ('schedule', {'schedule': '17 * * * *'}))

    def test_no_checker_is_dispatched_for_a_carry_over(self):
        for event_name, event in self.WAKES:
            gh = checks.ChecksGH()
            with self.subTest(event=event_name):
                state, receipt = self.prepare(gh, event_name, event)
                self.assertEqual((state, gh.dispatches, gh.writes), ({'packages': [], 'runs': {}}, [], []))
                receipt.assert_not_called()

    def test_checkers_run_as_before_for_every_other_routed_pull_request(self):
        dispatched = [('contribution-checks.yml', 'codex/protocol-b-checks/1/' + HEAD, {'package': checks.PACKAGE})]
        # An outside contributor's pull request on the same two events, after its admission.
        for event_name, event in self.WAKES:
            gh = checks.ChecksGH()
            gh.author_permission = 'read'
            with self.subTest(event=event_name):
                state, receipt = self.prepare(gh, event_name, event)
                self.assertEqual((state['packages'], gh.dispatches), ([checks.PACKAGE], dispatched))
                receipt.assert_called_once()
        # A collaborator's pull request after a review command, and on a pull request event.
        user = {'login': 'collaborator', 'type': 'User'}
        command = {'issue': {'number': 1}, 'comment': {'body': '/protocol-b review', 'user': user},
                   'sender': {'login': 'collaborator'}}
        for event_name, event in (('issue_comment', command), ('pull_request_target', {'pull_request': {'number': 1}})):
            gh = checks.ChecksGH()
            gh.permission = 'write'
            with self.subTest(event=event_name):
                state, receipt = self.prepare(gh, event_name, event)
                self.assertEqual((state['packages'], gh.dispatches), ([checks.PACKAGE], dispatched))
                receipt.assert_not_called()
        # A run of the unattended lane whose author has write access by now is no carry-over run.
        for event_name, event in self.WAKES:
            gh = checks.ChecksGH()
            with self.subTest(event=event_name, admission=True):
                state, receipt = self.prepare(gh, event_name, event, admission=True)
                self.assertEqual((state['packages'], gh.dispatches), ([checks.PACKAGE], dispatched))


if __name__ == '__main__':
    unittest.main()
