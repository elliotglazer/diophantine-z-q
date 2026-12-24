"""A failed GitHub read is sent again only at finalization, and that repeat never sends a write.

Offline. Covers the read repeat of the GitHub client and the read of a run
that a post-merge dispatch has just returned.
"""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import urllib.error

import test_gate as tg

gate = tg.gate
MERGE = 'd' * 40
STATE = {'number': 1, 'head': tg.HEAD, 'default': 'main', 'policy_ref': tg.BASE}
EDIT_QUERY = {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': 'IC_1'}}
MUTATION = {'query': 'mutation($id:ID!){enablePullRequestAutoMerge(input:{pullRequestId:$id,mergeMethod:MERGE})'
                     '{pullRequest{id}}}', 'variables': {'id': 'PR_1'}}


def refused(status):
    return gate.RequestError({'status': status, 'url': 'https://api.github.com/x', 'method': 'GET'})


class Wire:
    """Stands in for request(): gives the listed outcomes in order and keeps what was sent."""

    def __init__(self, *outcomes):
        self.outcomes, self.sent, self.slept = list(outcomes), [], []

    def request(self, url, headers, method='GET', data=None, **kwargs):
        self.sent.append((url, method, data))
        outcome = self.outcomes[len(self.sent) - 1]
        if isinstance(outcome, BaseException):
            raise outcome
        return outcome

    def run(self, action, retries=len(gate.READ_RETRY_WAITS)):
        client = gate.GitHub('x/y', 'fake')
        client.read_retries = retries
        with patch.object(gate, 'request', side_effect=self.request), \
                patch.object(gate.time, 'sleep', side_effect=self.slept.append):
            return action(client)


class ReadRepeat(unittest.TestCase):
    def failed(self, wire, action, **kwargs):
        with self.assertRaises(Exception) as raised:
            wire.run(action, **kwargs)
        return raised.exception

    def test_no_request_is_repeated_unless_a_client_is_told_to(self):
        self.assertEqual(gate.GitHub.read_retries, 0)
        self.assertEqual(gate.GitHub('x/y', 'fake').read_retries, 0)
        self.assertEqual(gate.OutsideReadBudget(gate.GitHub('x/y', 'fake'), [5]).read_retries, 0)
        for failure in (refused(503), urllib.error.URLError('reset')):
            wire = Wire(failure, {'never': 'read'})
            self.assertIs(self.failed(wire, lambda c: c.call('/pulls/1'), retries=0), failure)
            self.assertEqual((len(wire.sent), wire.slept), (1, []))

    def test_a_failed_read_is_sent_again_at_most_twice_with_the_stated_waits(self):
        self.assertEqual(gate.READ_RETRY_WAITS, (2, 5))
        wire = Wire(refused(503), {'number': 1})
        self.assertEqual(wire.run(lambda c: c.call('/pulls/1')), {'number': 1})
        self.assertEqual(wire.sent, [('https://api.github.com/repos/x/y/pulls/1', 'GET', None)] * 2)
        self.assertEqual(wire.slept, [2])
        wire = Wire(refused(502), urllib.error.URLError('reset'), {'number': 1})
        self.assertEqual(wire.run(lambda c: c.call('/pulls/1')), {'number': 1})
        self.assertEqual((len(wire.sent), wire.slept), (3, [2, 5]))
        last = refused(504)
        wire = Wire(refused(503), refused(503), last, {'never': 'read'})
        self.assertIs(self.failed(wire, lambda c: c.call('/pulls/1')), last)
        self.assertEqual((len(wire.sent), wire.slept), (3, [2, 5]))
        # One repeat allowed: the second failure is final.
        second = refused(503)
        wire = Wire(refused(503), second, {'never': 'read'})
        self.assertIs(self.failed(wire, lambda c: c.call('/pulls/1'), retries=1), second)
        self.assertEqual((len(wire.sent), wire.slept), (2, [2]))

    def test_only_these_failures_are_repeated(self):
        self.assertEqual(gate.READ_RETRY_STATUSES, {500, 502, 503, 504})
        for status in (500, 502, 503, 504):
            wire = Wire(refused(status), [])
            self.assertEqual(wire.run(lambda c: c.call('/pulls/1')), [])
            self.assertEqual(len(wire.sent), 2, status)
        for failure in (urllib.error.URLError('refused'), TimeoutError('timed out'), ConnectionResetError('reset')):
            wire = Wire(failure, [])
            self.assertEqual(wire.run(lambda c: c.call('/pulls/1')), [])
            self.assertEqual(len(wire.sent), 2, failure)
        for failure in (refused(400), refused(401), refused(403), refused(404), refused(409), refused(422),
                        refused(429), refused(501), ValueError('not JSON'), KeyError('shape')):
            wire = Wire(failure, {'never': 'read'})
            self.assertIs(self.failed(wire, lambda c: c.call('/pulls/1')), failure)
            self.assertEqual((len(wire.sent), wire.slept), (1, []), failure)

    def test_a_listing_repeats_only_the_page_that_failed(self):
        wire = Wire([{'id': n} for n in range(100)], refused(503), [{'id': 100}])
        self.assertEqual(len(wire.run(lambda c: c.pages('/issues/1/comments'))), 101)
        self.assertEqual([url.rsplit('page=', 1)[1] for url, _, _ in wire.sent], ['1', '2', '2'])

    def test_the_repeat_never_sends_a_write(self):
        writes = [('POST', {'body': 'x'}), ('PATCH', {'conclusion': 'success'}), ('PUT', {'sha': tg.HEAD}),
                  ('DELETE', None), ('POST', None), ('GET', {'a body': 'makes it no plain read'})]
        for method, data in writes:
            for failure in (refused(503), urllib.error.URLError('reset')):
                wire = Wire(failure, {'never': 'read'})
                self.assertIs(self.failed(wire, lambda c: c.call('/pulls/1/merge', method, data)), failure)
                self.assertEqual((len(wire.sent), wire.slept), (1, []), (method, failure))
        # A dispatch is a write, whatever the client was told about reads.
        failure = refused(503)
        wire = Wire(failure, {'workflow_run_id': 9})
        self.assertIs(self.failed(wire, lambda c: c.dispatch_workflow('headline.yml', 'main')), failure)
        self.assertEqual((len(wire.sent), wire.slept), (1, []))

    def test_of_all_graphql_requests_only_the_fixed_edit_query_is_a_read(self):
        wire = Wire(refused(502), {'data': {'node': None}})
        self.assertEqual(wire.run(lambda c: c.api('/graphql', 'POST', EDIT_QUERY)), {'data': {'node': None}})
        self.assertEqual(len(wire.sent), 2)
        others = [MUTATION, {**EDIT_QUERY, 'operationName': 'x'}, {'query': EDIT_QUERY['query'] + ' ', 'variables': {'id': 'IC_1'}},
                  {'query': EDIT_QUERY['query'], 'variables': {'id': 'IC_1', 'also': 1}},
                  {'query': EDIT_QUERY['query'], 'variables': {'id': 7}}]
        for data in others:
            failure = refused(502)
            wire = Wire(failure, {'never': 'read'})
            self.assertIs(self.failed(wire, lambda c: c.api('/graphql', 'POST', data)), failure)
            self.assertEqual((len(wire.sent), wire.slept), (1, []), data)
        # The same query to any other path is no read either.
        failure = refused(502)
        wire = Wire(failure, {'never': 'read'})
        self.assertIs(self.failed(wire, lambda c: c.api('/repos/x/y/graphql', 'POST', EDIT_QUERY)), failure)
        self.assertEqual(len(wire.sent), 1)

    def test_only_finalization_turns_the_repeat_on_and_for_both_clients(self):
        gh, app, errors, _ = tg.run_pipeline(finalize=False)
        self.assertEqual(errors, [])
        self.assertFalse(hasattr(gh, 'read_retries') or hasattr(app, 'read_retries'))
        gh, app, errors, _ = tg.run_pipeline()
        self.assertEqual(errors, [])
        self.assertEqual((gh.read_retries, app.read_retries), (2, 2))
        # The program sets it in one place besides the default of zero: the first lines of
        # finalization. So routing, admission, preparation and the review never repeat a read.
        assigned = [line.strip() for line in tg.source.splitlines() if 'read_retries =' in line]
        self.assertEqual(assigned, ['read_retries = 0', 'gh.read_retries = app.read_retries = len(READ_RETRY_WAITS)'])
        finalization = tg.source.split('\ndef publish():\n', 1)[1].split('\ndef ', 1)[0]
        self.assertIn(assigned[1], finalization.split("current = gh.call(f\"/pulls/{state['number']}\")", 1)[0])

    def finalized(self, waits):
        """The review runs on the fakes. Finalization then runs on two real clients
        whose requests reach the same fakes, and its first read fails once."""
        gh, app, failed, writes, errors = tg.FakeGH(), tg.FakeApp(), [], [], []
        fakes = {'fake-gh': gh, 'fake-app': app}

        def request(url, headers, method='GET', data=None, **kwargs):
            fake = fakes[headers['Authorization'].removeprefix('Bearer ')]
            path = url.removeprefix('https://api.github.com/repos/x/y')
            if fake is gh and method == 'GET' and path == '/pulls/1' and not failed:
                failed.append(path)
                raise refused(503)
            if method != 'GET':
                writes.append((method, path))
            return fake.call(path, method, data)

        with tempfile.TemporaryDirectory() as tmp:
            temp = Path(tmp)
            (temp / 'event.json').write_text(json.dumps({'pull_request': {'number': 1}}))
            env = {'MODE': 'test', 'TEST_PR': '1', 'GITHUB_EVENT_PATH': str(temp / 'event.json'),
                   'GITHUB_REPOSITORY': 'x/y', 'GITHUB_REF': 'refs/heads/main', 'GITHUB_SHA': tg.BASE,
                   'GITHUB_RUN_ID': '7', 'GITHUB_RUN_ATTEMPT': '1', 'GITHUB_STEP_SUMMARY': str(temp / 'summary'),
                   'GH_TOKEN': 'fake-gh', 'APP_TOKEN': 'fake-app', 'APP_ID': str(tg.APP_ID),
                   'OPENAI_API_KEY': 'fake-ai', 'ANTHROPIC_API_KEY': 'fake-anthropic'}
            with patch.dict('os.environ', env), patch.object(gate, 'OUT', temp / 'out'), \
                    patch.object(gate.Review, 'run', lambda self: tg.report()):
                with patch.object(gate, 'GitHub', side_effect=lambda repo, token: fakes[token]):
                    gate.main()
                # So far the check holds the round marker and no result.
                self.assertNotIn('conclusion', app.final)
                with patch.object(gate, 'request', side_effect=request), \
                        patch.object(gate, 'READ_RETRY_WAITS', waits), \
                        patch.object(gate.GitHub, 'text', lambda self, path, ref: gh.text(path, ref)), \
                        patch.object(gate.GitHub, 'pages', lambda self, path: gh.pages(path)), \
                        patch.object(gate.time, 'sleep') as sleep:
                    try:
                        gate.publish()
                    except Exception as error:
                        errors.append(error)
        self.assertEqual(failed, ['/pulls/1'])
        return app, writes, sleep, errors

    def test_finalization_survives_one_failed_read_and_publishes_the_round(self):
        """The loss this guards against: one HTTP 503 on a read after both reviews were paid for."""
        app, writes, sleep, errors = self.finalized(gate.READ_RETRY_WAITS)
        self.assertEqual(errors, [])
        sleep.assert_called_once_with(2)
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertIn(('PATCH', '/check-runs/20'), writes)

    def test_without_the_repeat_the_same_failure_loses_the_publication(self):
        app, writes, sleep, errors = self.finalized(())
        self.assertEqual([error.status for error in errors], [503])
        sleep.assert_not_called()
        # Nothing was published: the check still holds the round marker and no result.
        self.assertNotIn('conclusion', app.final)
        self.assertEqual(writes, [])


class DispatchedRun(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        out = patch.object(gate, 'OUT', self.out)
        out.start()
        self.addCleanup(out.stop)

    @staticmethod
    def not_yet(gh, times, status=404):
        """GitHub does not serve a new run for its first reads."""
        real, reads = gh.call, []

        def call(path, method='GET', data=None):
            if path.startswith('/actions/runs/') and method == 'GET':
                reads.append(path)
                if sum(1 for seen in reads if seen == path) <= times:
                    raise gate.RequestError({'status': status, 'method': 'GET', 'path': path})
            return real(path, method, data)
        gh.call = call
        return reads

    def test_the_waits_are_six_reads_within_one_minute(self):
        self.assertEqual(gate.DISPATCH_READ_WAITS, (2, 4, 8, 16, 30))
        self.assertEqual(sum(gate.DISPATCH_READ_WAITS), 60)

    def test_a_run_that_is_not_served_yet_is_read_again_and_never_dispatched_again(self):
        for times in (1, 3, 5):
            gh = tg.FakeGH()
            gh.complete_merge()
            reads = self.not_yet(gh, times)
            with patch.object(gate.time, 'sleep') as sleep:
                self.assertEqual(gate.confirm_and_dispatch(gh, STATE, MERGE), MERGE)
            self.assertEqual(gh.dispatches, [('research-checks.yml', {'ref': 'main'}), ('headline.yml', {'ref': 'main'})])
            self.assertEqual(len(reads), 2 * (times + 1))
            self.assertEqual([call.args[0] for call in sleep.call_args_list], list(gate.DISPATCH_READ_WAITS[:times]) * 2)
            for workflow in ('research-checks.yml', 'headline.yml'):
                receipt = json.loads((self.out / ('dispatch-' + workflow + '.json')).read_text())
                self.assertEqual(receipt['status'], 'run_confirmed')

    def test_a_run_that_never_appears_fails_after_the_sixth_read_as_before(self):
        gh = tg.FakeGH()
        gh.complete_merge()
        reads = self.not_yet(gh, 6)
        with patch.object(gate.time, 'sleep') as sleep, \
                self.assertRaisesRegex(RuntimeError, 'Post-merge dispatch needs reconciliation.*"status": 404'):
            gate.confirm_and_dispatch(gh, STATE, MERGE)
        # Both workflows were dispatched once each, and each run was read six times.
        self.assertEqual(len(gh.dispatches), 2)
        self.assertEqual(len(reads), 12)
        self.assertEqual([call.args[0] for call in sleep.call_args_list], list(gate.DISPATCH_READ_WAITS) * 2)
        receipt = json.loads((self.out / 'dispatch-headline.yml.json').read_text())
        self.assertEqual(receipt['status'], 'accepted')
        self.assertIn('404', receipt['error'])

    def test_the_wait_follows_a_404_only(self):
        for status in (403, 500, 503):
            gh = tg.FakeGH()
            gh.complete_merge()
            reads = self.not_yet(gh, 1, status)
            with patch.object(gate.time, 'sleep') as sleep, \
                    self.assertRaisesRegex(RuntimeError, 'Post-merge dispatch needs reconciliation'):
                gate.confirm_and_dispatch(gh, STATE, MERGE)
            sleep.assert_not_called()
            self.assertEqual((len(gh.dispatches), len(reads)), (2, 2))

    def test_in_finalization_the_client_first_repeats_a_failed_read_of_the_run(self):
        run = {'id': 5}
        wire = Wire(refused(503), refused(404), urllib.error.URLError('reset'), run)
        self.assertEqual(wire.run(lambda client: gate.dispatched_run(client, 5)), run)
        self.assertEqual([method for _, method, _ in wire.sent], ['GET'] * 4)
        # A wait of the client, the wait after the 404, and a wait of the client again.
        self.assertEqual(wire.slept, [2, 2, 2])
        # With the client's repeat off, the same first answer is final.
        wire = Wire(refused(503), run)
        with self.assertRaises(gate.RequestError) as raised:
            wire.run(lambda client: gate.dispatched_run(client, 5), retries=0)
        self.assertEqual((raised.exception.status, len(wire.sent), wire.slept), (503, 1, []))
        # Six answers of 404 are awaited at most. The client may have asked up to three times for each.
        wire = Wire(*([refused(503), refused(503), refused(404)] * 6))
        with self.assertRaises(gate.RequestError) as raised:
            wire.run(lambda client: gate.dispatched_run(client, 5))
        self.assertEqual((raised.exception.status, len(wire.sent)), (404, 18))
        self.assertEqual(wire.slept, [2, 5, 2, 2, 5, 4, 2, 5, 8, 2, 5, 16, 2, 5, 30, 2, 5])

    def test_the_read_itself(self):
        gh = tg.FakeGH()
        gh.dispatched_runs[5] = {'id': 5}
        reads = self.not_yet(gh, 2)
        with patch.object(gate.time, 'sleep') as sleep:
            self.assertEqual(gate.dispatched_run(gh, 5), {'id': 5})
        self.assertEqual((len(reads), [call.args[0] for call in sleep.call_args_list]), (3, [2, 4]))


if __name__ == '__main__':
    unittest.main()
