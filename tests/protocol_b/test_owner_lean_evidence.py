"""Owner-attested Lean evidence: the admin command, the input binding and the lane.

Offline. Every identity here is a fixture. The record factory follows the shape of
the record made from the build of pull request 185 on 21 December 2026, without the
fields that the move of the Lean project to the repository root retired.
"""
import base64
from contextlib import ExitStack
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import Mock, patch

from test_gate import gate, FakeGH, FakeApp, APP_ID, HEAD, BASE, changed, comment, envelope, report, report_comment, run_pipeline, workflow
import test_outside_runtime as outside_runtime
from test_outside_admission import candidate, response
from test_outside_screen import NOW, file as outside_file, pr as outside_pr

ROOT = Path(__file__).resolve().parents[2]
TREE_HEAD, TREE_BUILT, TREE_BASE, BUILT = '1' * 40, '2' * 40, '4' * 40, 'e' * 40
NAME = 'ZInQ.DegreeBound.headline_bounded'
PIN_BLOBS = {'openai-math.rev': b'c' * 40 + b'\n', 'lean-toolchain': b'leanprover/lean4:v4.34.1\n'}
PINS = {'library_commit': 'c' * 40, 'toolchain': 'leanprover/lean4:v4.34.1'}
# The registered statement files as the default branch holds them.
TARGET_BLOBS = {gate.OWNER_LEAN_TARGET_DIR + target['directory'] + '/' + name:
                (ROOT / gate.OWNER_LEAN_TARGET_DIR / target['directory'] / name).read_bytes()
                for target in gate.OWNER_LEAN_TARGETS.values() for name in target['files']}
TOOLS = {'con-leche': '7' * 64, 'lean': '8' * 64, 'lean4export': 'a' * 64}
MATHLIB = 'd' * 40


def blob(path, sha='9' * 40, mode='100644'):
    return {'path': path, 'mode': mode, 'type': 'blob', 'sha': sha}


ROOT_FILES = ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'openai-math.rev')


def tree():
    """The four bound root files, files in every bound folder and unrelated paths."""
    return [blob(name) for name in ROOT_FILES] + [
        blob('src/ZInQ/HeightBound.lean'), blob('src/ZInQKernel/Model/A.lean'), blob('src/README.md'),
        blob('comparator/challenge.lean'), blob('scripts/lean/verify.sh', mode='100755'),
        blob('scripts/lean/inputs.sha256'),
        blob('scripts/other.py'), blob('README.md'), blob('docs/x.md'), blob('research/note.md')]


def edited(path, **changes):
    entries = tree()
    next(e for e in entries if e['path'] == path).update(changes)
    return entries


def without(*paths):
    return [entry for entry in tree() if entry['path'] not in paths]


def record(binding=None, **changes):
    binding = binding or gate.owner_lean_binding(tree())
    value = {
        'schema': 'lean-evidence/v2', 'status': 'passed', 'provenance': 'owner_attested_local',
        'pull_request': 1, 'built_commit': HEAD, 'built_tree': TREE_HEAD, 'base_at_run': BASE,
        'input_binding': binding,
        'pins': dict(PINS, library_inventory_sha256='2' * 64),
        'build': {'lake_exit_code': 0, 'error_lines': 0, 'sorry_lines': 0, 'library_modules_rebuilt': 0,
                  'dependency_tree_differences': 0, 'dependency_tree_entries_same': 667208,
                  'patched_package_files': {'matched': 761, 'missing': 0, 'changed': 0},
                  'jobs': 26464, 'project_modules_built': 1375,
                  'staged_tree': {'files': binding['files'], 'sha256': binding['sha256']}},
        'theorems': [{
            'name': NAME, 'statement_files_sha256': dict(gate.OWNER_LEAN_TARGETS[NAME]['files']),
            'axioms_printed_by_build': ['propext', 'Classical.choice', 'Quot.sound'],
            'axiom_records_in_export': ['Classical.choice', 'Quot.sound', 'propext'],
            'export_sha256': '3' * 64, 'export_bytes': 9901609315, 'request_sha256': '4' * 64,
            'declarations': {'standalone': 487083, 'request': 2926, 'compared_solution': 487083},
            'standalone_verdict': 'con-leche: accepted 487083 declarations (--verified)',
            'comparison_verdicts': [
                'con-leche: accepted 2926 declarations, 1 axioms justified by the solution solution.ndjson '
                '(487083 declarations accepted) (--verified)',
                'con-leche: theorem ' + NAME + ' justified by the solution'],
            'control_rejected': 'con-leche: invalid: axiom ' + NAME + ' is not justified by the solution: the '
                                "solution's " + NAME + ' has another type [at axiom ' + NAME
                                + ', fold position 2926] (--verified)'}],
        'isolation': {'build_network': 'net=unreachable', 'build_uid': 1001,
                      'toolchain_unchanged_and_root_owned': 'yes',
                      'clean_guest_wall_check_before': {'pass': 12, 'fail': 0},
                      'clean_guest_wall_check_after': {'pass': 12, 'fail': 0},
                      'clean_mathlib_commit': MATHLIB},
        'tools_sha256': dict(TOOLS),
        'log_lists_sha256': {'build.sha256': '5' * 64, 'verify.sha256': '6' * 64}}
    value.update(changes)
    return value


def command(value, head=HEAD):
    return f'/protocol-b lean-evidence {head}\n```json\n{json.dumps(value, indent=1, sort_keys=True)}\n```'


def posted(value=None, user='owner', head=HEAD, ident=31):
    item = comment(command(value or record(), head), user)
    item.update(id=ident, html_url=f'https://github.com/x/y/pull/1#issuecomment-{ident}')
    return item


class OwnerGH(FakeGH):
    """A pull request by a write-access author that changes one proof module."""

    def __init__(self, files=None):
        super().__init__()
        self.pr['base']['repo'] = {'full_name': self.repo}
        self.files = files or [changed('src/ZInQ/HeightBound.lean')]
        self.pr['changed_files'] = len(self.files)
        self.trees = {HEAD: (TREE_HEAD, tree())}
        self.tree_reads, self.admins, self.truncated, self.missing = [], {'owner'}, set(), set()
        self.outside, self.permission_reads = set(), []
        self.blobs, self.blob_reads = {**PIN_BLOBS, **TARGET_BLOBS}, []
        # By tree id: fields that replace the answer's own, and a change to its rows.
        self.tree_answers, self.tree_edits = {}, {}
        # Every required check but the review check itself has passed on this head.
        self.check_runs = [{'id': i, 'name': name, 'head_sha': HEAD, 'status': 'completed',
                            'conclusion': 'success', 'app': {'id': 15368}}
                           for i, name in enumerate(sorted(self.required - {gate.CHECK}), 1)]

    def review_check_passed(self):
        """What GitHub shows once the App check is green, for a merge in live mode."""
        self.check_runs.append({'id': 900, 'name': gate.CHECK, 'head_sha': HEAD, 'status': 'completed',
                                'conclusion': 'success', 'app': {'id': APP_ID}})
        return self

    @staticmethod
    def folder_id(tree_id, folder):
        return hashlib.sha1(f'{tree_id}:{folder}'.encode()).hexdigest() if folder else tree_id

    def listed(self, files):
        """Rows as GitHub gives them: a file that the head has carries its blob there."""
        at_head = {e['path']: e['sha'] for e in self.trees[HEAD][1]}
        for item in files:
            item.setdefault('sha', at_head.get(item['filename'], 'f' * 40))
        return files

    def base_entries(self):
        """Unless a test sets a base: the one whose difference from the head is the list of changed files."""
        entries = {e['path']: dict(e) for e in self.trees[HEAD][1]}
        for item in self.files:
            path, status = item['filename'], item.get('status')
            if status == 'removed':
                entries.setdefault(path, blob(path, sha='0' * 40))
            elif status in ('added', 'renamed', 'copied'):
                entries.pop(path, None)
            elif path in entries:
                entries[path]['sha'] = '0' * 40
            if status == 'renamed':
                entries.setdefault(item['previous_filename'], blob(item['previous_filename'], sha='0' * 40))
        return list(entries.values())

    def commits(self):
        return {BASE: (TREE_BASE, self.base_entries()), **self.trees}

    def listing(self, ident, recursive):
        """Serve one folder of a flat fixture tree the way the Git trees API does."""
        for tree_id, entries in self.commits().values():
            folders = {''} | {'/'.join(e['path'].split('/')[:n]) for e in entries for n in range(1, e['path'].count('/') + 1)}
            for folder in folders:
                if self.folder_id(tree_id, folder) != ident:
                    continue
                prefix = folder + '/' if folder else ''
                rows = [{**e, 'path': e['path'][len(prefix):]} for e in entries if e['path'].startswith(prefix)]
                below = {'/'.join(row['path'].split('/')[:n]) for row in rows for n in range(1, row['path'].count('/') + 1)}
                rows += [{'path': name, 'mode': '040000', 'type': 'tree', 'sha': self.folder_id(tree_id, prefix + name)}
                         for name in below]
                return rows if recursive else [row for row in rows if '/' not in row['path']]
        raise AssertionError(('unknown tree', ident))

    def pages(self, path):
        return self.listed(self.files) if path.endswith('/files') else super().pages(path)

    def blob(self, path, ref):
        self.blob_reads.append((path, ref))
        if path in self.missing:
            # The real client turns a 404 into this ValueError.
            raise ValueError(f'File {path!r} was not found at commit {ref} (HTTP 404).')
        return self.blobs[path]

    def text(self, path, ref):
        return self.blob(path, ref).decode() if path in self.blobs else super().text(path, ref)

    def call(self, path, method='GET', data=None):
        if path.startswith('/git/commits/'):
            commit, commits = path.rsplit('/', 1)[1], self.commits()
            if commit not in commits:
                raise gate.RequestError({'status': 404, 'path': path})
            return {'sha': commit, 'tree': {'sha': commits[commit][0]}}
        if path.startswith('/git/trees/'):
            ident, _, query = path.split('/')[3].partition('?')
            self.tree_reads.append(path)
            rows = self.tree_edits.get(ident, list)(self.listing(ident, query == 'recursive=1'))
            return {'sha': ident, 'truncated': ident in self.truncated, 'tree': rows,
                    **self.tree_answers.get(ident, {})}
        if path.endswith('/permission'):
            login = path.split('/')[2]
            self.permission_reads.append(login)
            return {'permission': 'admin' if login in self.admins else 'read' if login in self.outside else 'write'}
        return super().call(path, method, data)


class RegisteredTargets(unittest.TestCase):
    def test_pinned_hashes_equal_the_statement_files(self):
        for name, target in gate.OWNER_LEAN_TARGETS.items():
            folder = ROOT / gate.OWNER_LEAN_TARGET_DIR / target['directory']
            self.assertEqual({p.name for p in folder.glob('*.lean')}, set(target['files']), name)
            for file, digest in target['files'].items():
                self.assertEqual(hashlib.sha256((folder / file).read_bytes()).hexdigest(), digest, file)

    def test_statement_files_import_mathlib_or_each_other_only(self):
        for target in gate.OWNER_LEAN_TARGETS.values():
            folder = ROOT / gate.OWNER_LEAN_TARGET_DIR / target['directory']
            local = {Path(file).stem for file in target['files']}
            for file in target['files']:
                imports = [line.split()[1] for line in (folder / file).read_text(encoding='utf-8').splitlines()
                           if line.startswith('import ')]
                self.assertTrue(imports, file)
                for module in imports:
                    self.assertTrue(module.startswith('Mathlib.') or module in local, (file, module))

    def test_the_bound_paths_cover_what_the_project_reads(self):
        # The build file on the default branch names where the project's sources are.
        lake = (ROOT / 'lakefile.toml').read_text(encoding='utf-8')
        folders = re.findall(r'^srcDir\s*=\s*"([^"]*)"', lake, re.M)
        tables = re.findall(r'^\[\[(?:lean_lib|lean_exe)\]\]', lake, re.M)
        # A library with no srcDir would read its sources from the root, which no record binds.
        self.assertTrue(tables)
        self.assertEqual(len(folders), len(tables))
        for folder in folders:
            self.assertIn(folder.rstrip('/') + '/', gate.OWNER_LEAN_INPUT_ROOTS, folder)
        # Every other place it names is the fetched library, which a record identifies by its pin.
        others = re.findall(r'^(?:packagesDir|path)\s*=\s*"([^"]*)"', lake, re.M)
        self.assertTrue(others)
        for value in others:
            self.assertIn(value.split('/')[0], gate.OWNER_LEAN_RESERVED, value)
        for name in gate.OWNER_LEAN_INPUT_FILES:
            self.assertTrue((ROOT / name).is_file(), name)
        for root in gate.OWNER_LEAN_INPUT_ROOTS:
            self.assertTrue((ROOT / root).is_dir(), root)
        self.assertFalse((ROOT / 'lakefile.lean').exists())
        # The project's own input list names bound paths only.
        listed = [line.split('  ', 1)[1] for line in
                  (ROOT / 'scripts/lean/inputs.sha256').read_text(encoding='utf-8').splitlines()]
        self.assertTrue(listed)
        for path in listed:
            self.assertTrue(path.startswith(gate.OWNER_LEAN_INPUT_ROOTS) or path in gate.OWNER_LEAN_INPUT_FILES, path)
            self.assertTrue((ROOT / path).is_file(), path)


class Command(unittest.TestCase):
    def test_round_trip(self):
        value = record()
        self.assertEqual(gate.parse_owner_lean_command(command(value)), (HEAD, value))
        self.assertEqual(gate.parse_owner_lean_command('\n' + command(value).replace('\n', '\r\n') + '\n'), (HEAD, value))
        self.assertLess(len(command(value).encode()), gate.OWNER_LEAN_LIMIT // 4)

    def test_refusals(self):
        good = command(record())
        fence = f'/protocol-b lean-evidence {HEAD}\n```json\n%s\n```'
        for body in [good + '\nPlease accept.', 'A note first.\n' + good, good.replace(HEAD, HEAD.upper()),
                     good.replace(HEAD, HEAD[:39]), good.replace('```json', '```'), good + '\n```json\n{}\n```',
                     good.replace('/protocol-b lean-evidence', '/protocol-b  lean-evidence'),
                     fence % '[1]', fence % '{"a": 1, "a": 2}', fence % '{"a": NaN}', fence % '{"a": 1',
                     fence % ('[' * 100000 + ']' * 100000)[:gate.OWNER_LEAN_LIMIT // 2],
                     command({'pad': 'x' * gate.OWNER_LEAN_LIMIT}), fence % '{"a": "\ud800"}' + '\ud800',
                     None, '', '/protocol-b review']:
            self.assertIsNone(gate.parse_owner_lean_command(body), str(body)[:80])

    def test_the_command_starts_no_run_and_is_no_other_command(self):
        # The workflow condition names the three commands that start a run.
        self.assertNotIn('lean-evidence', workflow.split('PROTOCOL_B_PYTHON', 1)[0])
        self.assertIsNone(gate.parse_override_command(command(record())))
        gh = OwnerGH()
        item = posted()
        gh.comments = [item]
        provider = Mock(side_effect=AssertionError('An evidence comment starts no review'))
        _, app, errors, state = run_pipeline(gh, provider=provider, finalize=False,
                                             event={'issue': {'number': 1}, 'comment': item, 'sender': {'login': 'owner'}})
        provider.assert_not_called()
        self.assertEqual((errors, state, app.created), ([], None, []))


class Binding(unittest.TestCase):
    # The fixture tree also has src/README.md, which no record binds.
    BOUND = ROOT_FILES + ('src/ZInQ/HeightBound.lean', 'src/ZInQKernel/Model/A.lean',
                          'comparator/challenge.lean', 'scripts/lean/verify.sh', 'scripts/lean/inputs.sha256')

    def test_counts_every_bound_file_and_nothing_else(self):
        binding = gate.owner_lean_binding(tree())
        self.assertEqual(set(binding), {'roots', 'root_files', 'unbound_names', 'files', 'sha256'})
        self.assertEqual(binding['files'], len(self.BOUND))
        self.assertEqual(binding['roots'], list(gate.OWNER_LEAN_INPUT_ROOTS))
        self.assertEqual(binding['root_files'], list(gate.OWNER_LEAN_INPUT_FILES))
        self.assertEqual(binding['unbound_names'], ['README.md'])
        for path in self.BOUND:
            self.assertNotEqual(gate.owner_lean_binding(edited(path, sha='0' * 40)), binding, path)
        for path in ['scripts/other.py', 'README.md', 'docs/x.md', 'research/note.md', 'src/README.md']:
            self.assertEqual(gate.owner_lean_binding(edited(path, sha='0' * 40)), binding, path)

    def test_a_file_named_readme_md_is_not_bound_and_nothing_like_it_is_left_out(self):
        self.assertEqual(gate.OWNER_LEAN_UNBOUND_NAMES, ('README.md',))
        binding = gate.owner_lean_binding(tree())
        # Present or absent, with any content and either file mode, at any depth of any bound folder.
        self.assertEqual(gate.owner_lean_binding(without('src/README.md')), binding)
        self.assertEqual(gate.owner_lean_binding(edited('src/README.md', mode='100755')), binding)
        for path in ('comparator/README.md', 'scripts/lean/README.md', 'src/ZInQ/README.md', 'src/a/b/c/README.md'):
            self.assertEqual(gate.owner_lean_binding(tree() + [blob(path)]), binding, path)
        # The name is exact, and it is the name of the file, not of a folder above it.
        for path in ('src/readme.md', 'src/Readme.md', 'src/README.MD', 'src/README', 'src/README.md.bak', 'src/README.mdx',
                     'src/xREADME.md', 'src/ZInQ/README.md.lean', 'src/README.md/A.lean', 'comparator/README.md/notes.txt',
                     'scripts/lean/README.txt', 'src/README.lean', 'src/NOTICE', 'src/README.md '):
            changed_binding = gate.owner_lean_binding(tree() + [blob(path)])
            self.assertEqual(changed_binding['files'], binding['files'] + 1, path)
            self.assertNotEqual(changed_binding['sha256'], binding['sha256'], path)
        # A root file with the name is no bound path, and the four bound root files stay bound.
        self.assertEqual(gate.owner_lean_binding(edited('README.md', sha='0' * 40)), binding)
        # It is still checked like any other entry before it is left out.
        for entry in (blob('comparator/README.md', mode='120000'),
                      {'path': 'scripts/lean/README.md', 'mode': '160000', 'type': 'commit', 'sha': '4' * 40},
                      blob('src/ZInQ/\nx/README.md'), blob('comparator/README.md', mode='100664'),
                      blob('comparator/README.md', sha='xyz')):
            with self.assertRaises(ValueError):
                gate.owner_lean_binding(tree() + [entry])
        with self.assertRaisesRegex(ValueError, 'Malformed source tree'):
            gate.owner_lean_binding(tree() + [blob('comparator/README.md'), blob('comparator/README.md')])
        # A folder that holds nothing but such a file has no build input.
        with self.assertRaisesRegex(ValueError, 'no build input at comparator/'):
            gate.owner_lean_binding([e for e in tree() if not e['path'].startswith('comparator/')]
                                    + [blob('comparator/README.md')])

    def test_the_repository_has_three_such_files_and_no_list_names_one(self):
        found = sorted(str(path.relative_to(ROOT)).replace(os.sep, '/') for root in gate.OWNER_LEAN_INPUT_ROOTS
                       for path in (ROOT / root).rglob('README.md'))
        self.assertEqual(found, ['comparator/README.md', 'scripts/lean/README.md', 'src/README.md'])
        listed = [line.split('  ', 1)[1] for line in
                  (ROOT / 'scripts/lean/inputs.sha256').read_text(encoding='utf-8').splitlines()]
        self.assertFalse([path for path in listed if path.rsplit('/', 1)[-1] in gate.OWNER_LEAN_UNBOUND_NAMES])

    def test_the_hash_is_over_mode_id_and_path_in_path_order(self):
        rows = sorted((e['path'], e['mode'], e['sha']) for e in tree() if e['path'] in self.BOUND)
        joined = ''.join(f'{mode} {sha}\t{path}\n' for path, mode, sha in rows).encode()
        self.assertEqual(gate.owner_lean_binding(tree())['sha256'], hashlib.sha256(joined).hexdigest())

    def test_added_removed_and_mode_changes_count(self):
        binding = gate.owner_lean_binding(tree())
        self.assertEqual(gate.owner_lean_binding(tree() + [blob('src/ZInQ/Extra.lean')])['files'], len(self.BOUND) + 1)
        self.assertNotEqual(gate.owner_lean_binding(edited('scripts/lean/verify.sh', mode='100644')), binding)
        self.assertEqual(gate.owner_lean_binding([e for e in tree() if e['path'] != 'src/ZInQKernel/Model/A.lean'])['files'],
                         len(self.BOUND) - 1)
        self.assertEqual(gate.owner_lean_binding(list(reversed(tree()))), binding)

    def test_every_file_under_a_bound_folder_counts_and_no_lookalike_does(self):
        binding = gate.owner_lean_binding(tree())
        for path, counted in [('src/ZInQ/README.md', False), ('src/ZInQ/NOTES.md', True), ('src/licences/Mathlib/LICENSE', True),
                              ('comparator/notes.txt', True), ('scripts/lean/results.txt', True),
                              ('srcs/A.lean', False), ('src.lean', False), ('scripts/leaner/x.py', False),
                              ('scripts/lean.py', False), ('comparator.md', False), ('docs/src/A.lean', False),
                              ('lean/lakefile.toml', False), ('docs/lean-toolchain', False),
                              ('openai-math.rev.bak', False), ('qualitative/proof/A.lean', False),
                              ('ZInQKernel/A.lean', False)]:
            self.assertEqual(gate.owner_lean_binding(tree() + [blob(path)]) != binding, counted, path)

    def test_links_submodules_and_control_characters_are_refused(self):
        for extra in [blob('src/ZInQ/Link.lean', mode='120000'), blob('comparator/Link.lean', mode='120000'),
                      {'path': 'src/vendor', 'mode': '160000', 'type': 'commit', 'sha': '4' * 40},
                      {'path': 'scripts/lean/vendor', 'mode': '160000', 'type': 'commit', 'sha': '4' * 40},
                      blob('src/ZInQ/a\n100644 ' + '0' * 40 + '\tsrc/ZInQ/b.lean')]:
            with self.assertRaises(ValueError):
                gate.owner_lean_binding(tree() + [extra])
        for name in ROOT_FILES:
            with self.assertRaisesRegex(ValueError, 'submodule or symbolic link'):
                gate.owner_lean_binding(edited(name, mode='120000'))
        # The same things outside the bound paths are no concern of a record.
        gate.owner_lean_binding(tree() + [blob('docs/Link.lean', mode='120000'),
                                          {'path': 'vendor', 'mode': '160000', 'type': 'commit', 'sha': '4' * 40}])

    def test_a_malformed_entry_is_refused(self):
        for entries in (edited('src/README.md', mode='100664'), edited('src/README.md', sha='xyz'),
                        edited('lakefile.toml', sha=None), edited('comparator/challenge.lean', sha='9' * 39),
                        tree() + [blob('src/README.md')], tree() + [blob('lean-toolchain', sha='0' * 40)]):
            with self.assertRaisesRegex(ValueError, 'Malformed source tree'):
                gate.owner_lean_binding(entries)

    def test_a_head_without_a_bound_folder_or_root_file_is_refused(self):
        for name in ROOT_FILES:
            with self.assertRaisesRegex(ValueError, 'no build input at ' + re.escape(name) + r'\.'):
                gate.owner_lean_binding([e for e in tree() if e['path'] != name])
        for root in gate.OWNER_LEAN_INPUT_ROOTS:
            with self.assertRaisesRegex(ValueError, 'no build input at ' + re.escape(root) + r'\.'):
                gate.owner_lean_binding([e for e in tree() if not e['path'].startswith(root)])
        with self.assertRaisesRegex(ValueError, 'A gate change must name the Lean inputs first'):
            gate.owner_lean_binding([blob('README.md')])
        # The layout before the move to the root has none of them.
        with self.assertRaisesRegex(ValueError, 'no build input at lakefile.toml'):
            gate.owner_lean_binding([blob('qualitative/lakefile.toml'), blob('qualitative/proof/A.lean'),
                                     blob('lean/ZInQ/Basic.lean'), blob('ZInQKernel/Model/A.lean')])


class Record(unittest.TestCase):
    PINS = PINS

    def check(self, value, number=1, entries=None, pins=None):
        gate.validate_owner_lean_record(value, number, gate.owner_lean_binding(entries or tree()), pins or self.PINS)

    def refused(self, edit, reason, **kwargs):
        value = record()
        edit(value)
        with self.assertRaisesRegex(ValueError, 'Lean evidence refused: ' + reason):
            self.check(value, **kwargs)

    def test_a_passed_record_of_these_inputs_is_accepted(self):
        self.check(record())
        self.check(record(note='extra fields are allowed'))

    def test_identity(self):
        self.refused(lambda r: None, 'another pull request', number=2)
        self.refused(lambda r: r.update(schema='lean-evidence/v1'), 'schema is not lean-evidence/v2')
        self.refused(lambda r: r.update(schema='lean-evidence/v3'), 'schema')
        self.refused(lambda r: r.pop('schema'), 'schema')
        self.refused(lambda r: r.update(status='failed'), 'status')
        self.refused(lambda r: r.update(provenance='ci'), 'provenance')
        self.refused(lambda r: r.update(pull_request='1'), 'another pull request')
        self.refused(lambda r: r.update(pull_request=True), 'another pull request')
        self.refused(lambda r: r.update(built_commit='e9e454f5'), 'built_commit')
        self.refused(lambda r: r.pop('built_tree'), 'built_tree')
        self.refused(lambda r: r.update(base_at_run=None), 'base_at_run')

    def test_binding_and_pins(self):
        self.refused(lambda r: None, 'build inputs differ', entries=edited('src/ZInQKernel/Model/A.lean', sha='0' * 40))
        self.refused(lambda r: None, 'build inputs differ', entries=edited('openai-math.rev', sha='0' * 40))
        self.refused(lambda r: r['input_binding'].update(excluded=['src/README.md']), 'build inputs differ')
        # A record made while files named README.md were bound says so by its form.
        another_rule = 'the record binds its inputs by another rule about files named README.md; a new build is needed'
        self.refused(lambda r: r['input_binding'].pop('unbound_names'), another_rule)
        for names in ([], ['README.md', 'NOTICE'], ['readme.md'], 'README.md', None):
            self.refused(lambda r, names=names: r['input_binding'].update(unbound_names=names), another_rule)
        # A record without a binding is refused with the reason it always had.
        self.refused(lambda r: r.update(input_binding=None), 'build inputs differ')
        self.refused(lambda r: r.update(input_binding=[]), 'build inputs differ')

        def as_before(r):
            rows = sorted((e['path'], e['mode'], e['sha']) for e in tree()
                          if e['path'].startswith(gate.OWNER_LEAN_INPUT_ROOTS) or e['path'] in gate.OWNER_LEAN_INPUT_FILES)
            joined = ''.join(f'{mode} {sha}\t{path}\n' for path, mode, sha in rows).encode()
            r['input_binding'] = {'roots': list(gate.OWNER_LEAN_INPUT_ROOTS), 'root_files': list(gate.OWNER_LEAN_INPUT_FILES),
                                  'files': len(rows), 'sha256': hashlib.sha256(joined).hexdigest()}
            r['build']['staged_tree'] = {'files': len(rows), 'sha256': r['input_binding']['sha256']}

        self.refused(as_before, another_rule)
        # The staged tree of a build that staged a README.md is not the binding.
        self.refused(lambda r: r['build']['staged_tree'].update(files=r['input_binding']['files'] + 1),
                     'build: the staged tree is not exactly the bound inputs')
        self.refused(lambda r: r['input_binding'].update(roots=['src/']), 'build inputs differ')
        self.refused(lambda r: r['input_binding'].update(root_files=['lakefile.toml']), 'build inputs differ')
        self.refused(lambda r: r['input_binding'].pop('root_files'), 'build inputs differ')
        self.refused(lambda r: None, 'pin differs from this head: library_commit', pins=dict(self.PINS, library_commit='d' * 40))
        self.refused(lambda r: None, 'pin differs from this head: toolchain', pins=dict(self.PINS, toolchain='leanprover/lean4:v4.35.0'))
        self.refused(lambda r: None, 'pin differs', pins=dict(self.PINS, library_commit=''))
        self.refused(lambda r: r['pins'].pop('toolchain'), 'pin differs from this head: toolchain')
        self.refused(lambda r: r['pins'].update(library_commit=None), 'pin differs from this head: library_commit')
        self.refused(lambda r: r['pins'].pop('library_inventory_sha256'), 'library inventory')
        # A record may say more about its pins than the two the gate reads from the head.
        value = record()
        value['pins']['note'] = 'more'
        self.check(value)

    def test_build(self):
        for field in ('lake_exit_code', 'error_lines', 'sorry_lines', 'library_modules_rebuilt', 'dependency_tree_differences'):
            self.refused(lambda r, f=field: r['build'].update({f: 1}), 'build: ' + field)
            self.refused(lambda r, f=field: r['build'].update({f: False}), 'build: ' + field)
            self.refused(lambda r, f=field: r['build'].pop(f), 'build: ' + field)
        self.refused(lambda r: r['build']['patched_package_files'].update(changed=1), 'build: patched package files')
        self.refused(lambda r: r['build']['patched_package_files'].update(missing=1), 'build: patched package files')
        self.refused(lambda r: r['build']['patched_package_files'].update(missing=False), 'build: patched package files')
        self.refused(lambda r: r['build']['patched_package_files'].pop('matched'), 'build: patched package files')
        self.refused(lambda r: r['build'].pop('patched_package_files'), 'build: patched package files')
        self.refused(lambda r: r['build'].update(project_modules_built=0), 'build: project_modules_built')

    def test_the_staged_tree_must_be_exactly_the_bound_files(self):
        self.refused(lambda r: r['build'].pop('staged_tree'), 'build: the staged tree is not exactly the bound inputs')
        self.refused(lambda r: r['build']['staged_tree'].update(sha256='0' * 64), 'build: the staged tree')
        self.refused(lambda r: r['build'].update(staged_tree=r['input_binding']), 'build: the staged tree')

    def test_a_build_on_more_or_other_files_than_the_bound_ones_is_refused(self):
        # A module may read any file of the folder it is built in while it
        # elaborates. Here the build ran on a checkout that held the documents too.
        with patch.object(gate, 'OWNER_LEAN_INPUT_ROOTS', gate.OWNER_LEAN_INPUT_ROOTS + ('docs/',)):
            whole = gate.owner_lean_binding(tree())
        self.assertEqual(whole['files'], gate.owner_lean_binding(tree())['files'] + 1)
        self.refused(lambda r: r['build'].update(staged_tree={'files': whole['files'], 'sha256': whole['sha256']}),
                     'build: the staged tree is not exactly the bound inputs')
        # The same count with another file in place of a bound one.
        swapped = gate.owner_lean_binding([e for e in tree() if e['path'] != 'src/ZInQKernel/Model/A.lean']
                                          + [blob('src/ZInQ/Other.lean')])
        self.assertEqual(swapped['files'], gate.owner_lean_binding(tree())['files'])
        self.refused(lambda r: r['build'].update(staged_tree={'files': swapped['files'], 'sha256': swapped['sha256']}),
                     'build: the staged tree is not exactly the bound inputs')

    def test_tools_and_the_clean_verifier_are_named(self):
        self.refused(lambda r: r.pop('tools_sha256'), 'tool hashes')
        self.refused(lambda r: r['tools_sha256'].pop('con-leche'), 'tool hashes')
        self.refused(lambda r: r['tools_sha256'].update(lean='abc'), 'tool hashes')
        self.refused(lambda r: r['isolation'].pop('clean_mathlib_commit'), 'isolation: clean verifier Mathlib commit')
        self.refused(lambda r: r['isolation'].update(clean_mathlib_commit='main'), 'isolation: clean verifier Mathlib commit')
        value = record()
        value['tools_sha256']['lake'] = 'b' * 64
        self.check(value)

    def test_theorems(self):
        first = lambda r: r['theorems'][0]
        self.refused(lambda r: r.update(theorems=[]), 'theorem list')
        self.refused(lambda r: first(r).update(name='ZInQ.Bridge.headline'), 'theorem list')
        self.refused(lambda r: r['theorems'].append(copy.deepcopy(first(r))), 'theorem list')
        self.refused(lambda r: first(r)['statement_files_sha256'].update({'ReferenceBounds.lean': '0' * 64}), NAME + ': statement files')
        self.refused(lambda r: first(r)['statement_files_sha256'].pop('WrongBound.lean'), NAME + ': statement files')
        self.refused(lambda r: first(r)['axioms_printed_by_build'].append('sorryAx'), NAME + ': axioms outside')
        self.refused(lambda r: first(r).update(axiom_records_in_export=['propext']), NAME + ': axioms outside')
        self.refused(lambda r: first(r).update(axioms_printed_by_build=['propext', 'Lean.ofReduceBool'],
                                               axiom_records_in_export=['propext', 'Lean.ofReduceBool']), NAME + ': axioms outside')
        self.refused(lambda r: first(r).update(standalone_verdict='con-leche: accepted 487083 declarations'), NAME + ': standalone verdict')
        self.refused(lambda r: first(r)['declarations'].update(standalone=487084), NAME + ': solution counts differ')
        self.refused(lambda r: first(r)['declarations'].update(request=2927), NAME + ': comparison verdict')
        self.refused(lambda r: first(r).update(comparison_verdicts=first(r)['comparison_verdicts'][:1]), NAME + ': comparison verdicts')
        self.refused(lambda r: first(r)['comparison_verdicts'].__setitem__(
            1, 'con-leche: theorem ZInQ.Bridge.headline justified by the solution'), NAME + ': theorem verdict')
        self.refused(lambda r: first(r).update(control_rejected=None), NAME + ': the wrong-type control')
        self.refused(lambda r: first(r).update(
            control_rejected='con-leche: accepted 2926 declarations, 1 axioms justified by the solution'), NAME + ': the wrong-type control')
        self.refused(lambda r: first(r).update(export_sha256='a2515e4a'), NAME + ': export or request')

    def test_isolation_and_logs(self):
        self.refused(lambda r: r['isolation'].update(build_network='net=up'), 'isolation: the build had a network')
        self.refused(lambda r: r['isolation'].update(build_uid=0), 'isolation: the build ran as root')
        self.refused(lambda r: r['isolation'].update(build_uid=True), 'isolation: the build ran as root')
        self.refused(lambda r: r['isolation'].update(toolchain_unchanged_and_root_owned='no'), 'isolation: toolchain')
        self.refused(lambda r: r['isolation']['clean_guest_wall_check_after'].update(fail=1), 'isolation: clean_guest_wall_check_after')
        self.refused(lambda r: r['isolation'].update(clean_guest_wall_check_before={'pass': 0, 'fail': 0}), 'isolation: clean_guest_wall_check_before')
        self.refused(lambda r: r.pop('isolation'), 'isolation')
        self.refused(lambda r: r.update(log_lists_sha256={}), 'log lists')
        self.refused(lambda r: r['log_lists_sha256'].update({'build.sha256': 'abc'}), 'log lists')


class Evidence(unittest.TestCase):
    def read(self, gh):
        return gate.owner_lean_evidence(gh, gh.pr, gh.comments)

    def test_an_unedited_admin_record_is_accepted(self):
        gh = OwnerGH()
        gh.comments = [comment('Looks good.', 'author'), posted()]
        got = self.read(gh)
        self.assertEqual((got['comment'], got['admin'], got['provenance']), (31, 'owner', 'owner_attested_local'))
        self.assertEqual((got['head'], got['base'], got['attested_head'], got['built_tree']), (HEAD, BASE, HEAD, TREE_HEAD))
        self.assertEqual((got['built_commit'], got['base_at_run'], got['pins']), (HEAD, BASE, PINS))
        self.assertEqual(got['input_binding'], gate.owner_lean_binding(tree()))
        self.assertEqual(got['theorems'], [NAME])
        self.assertEqual((got['tools_sha256'], got['clean_mathlib_commit']), (TOOLS, MATHLIB))
        self.assertEqual(got['record_sha256'], hashlib.sha256(json.dumps(record(), sort_keys=True).encode()).hexdigest())
        # One listing of the commit's top folder, one of scripts/ on the way down, one subtree per bound folder.
        self.assertEqual(len(gh.tree_reads), 5)
        self.assertEqual(sum(read.endswith('?recursive=1') for read in gh.tree_reads), 3)
        self.assertNotIn(TREE_HEAD + '?recursive=1', ' '.join(gh.tree_reads))

    def test_bound_folders_are_read_as_subtrees_and_must_be_complete(self):
        gh = OwnerGH()
        self.assertEqual(gate.owner_lean_binding(gate.owner_lean_entries(gh, TREE_HEAD)), gate.owner_lean_binding(tree()))
        for folder in ('', 'src', 'comparator', 'scripts', 'scripts/lean'):
            for answer in ({'truncated': True}, {'sha': '0' * 40}, {'tree': None}, {'tree': {}}):
                gh = OwnerGH()
                gh.tree_answers = {gh.folder_id(TREE_HEAD, folder): answer}
                with self.subTest(folder=folder, answer=answer), self.assertRaisesRegex(ValueError, 'Incomplete source tree'):
                    gate.owner_lean_entries(gh, TREE_HEAD)
        # A folder that is no bound one is never read.
        gh = OwnerGH()
        gh.truncated = {gh.folder_id(TREE_HEAD, 'docs'), gh.folder_id(TREE_HEAD, 'research')}
        gate.owner_lean_entries(gh, TREE_HEAD)
        self.assertNotIn(TREE_HEAD + '?recursive=1', ' '.join(gh.tree_reads))

    def test_a_malformed_listing_is_refused(self):
        edits = {'a name twice': lambda rows: rows + [dict(rows[0])],
                 'no name': lambda rows: rows + [{'mode': '100644', 'type': 'blob', 'sha': '9' * 40}],
                 'an empty name': lambda rows: rows + [blob('')],
                 'a name that is no text': lambda rows: rows + [blob(7)],
                 'a row that is no object': lambda rows: rows + ['src']}
        for folder in ('', 'src', 'comparator', 'scripts', 'scripts/lean'):
            for name, edit in edits.items():
                gh = OwnerGH()
                gh.tree_edits = {gh.folder_id(TREE_HEAD, folder): edit}
                with self.subTest(folder=folder, edit=name), self.assertRaisesRegex(ValueError, 'Malformed source tree'):
                    gate.owner_lean_entries(gh, TREE_HEAD)

    def test_every_bound_folder_and_root_file_must_be_there_as_what_it_is(self):
        def entries(listing):
            gh = OwnerGH()
            gh.trees[HEAD] = (TREE_HEAD, listing)
            return gate.owner_lean_entries(gh, TREE_HEAD)

        module = {'mode': '160000', 'type': 'commit', 'sha': '4' * 40}
        for root in gate.OWNER_LEAN_INPUT_ROOTS:
            without = [e for e in tree() if not e['path'].startswith(root)]
            for listing in (without, without + [blob(root[:-1])], without + [blob(root[:-1], mode='120000')],
                            without + [dict(module, path=root[:-1])]):
                with self.subTest(root=root), self.assertRaisesRegex(
                        ValueError, 'missing or is not an ordinary folder: ' + re.escape(root)):
                    entries(listing)
        no_scripts = [e for e in tree() if not e['path'].startswith('scripts/')]
        for listing in (no_scripts, no_scripts + [blob('scripts')], no_scripts + [dict(module, path='scripts')]):
            with self.assertRaisesRegex(ValueError, 'missing or is not an ordinary folder: scripts/lean/'):
                entries(listing)
        for name in ROOT_FILES:
            without = [e for e in tree() if e['path'] != name]
            for listing in (without, without + [blob(name + '/inner')], without + [dict(module, path=name)]):
                with self.subTest(name=name), self.assertRaisesRegex(
                        ValueError, 'at the root is missing or is not a file: ' + re.escape(name)):
                    entries(listing)
        # A link in place of a root file is listed as a file, and the binding refuses it.
        with self.assertRaisesRegex(ValueError, 'submodule or symbolic link'):
            gate.owner_lean_binding(entries(edited('lean-toolchain', mode='120000')))

    def test_a_head_that_tracks_a_reserved_name_is_refused(self):
        module = {'mode': '160000', 'type': 'commit', 'sha': '4' * 40}
        for extra, name in [(blob('lakefile.lean'), 'lakefile.lean'), (blob('openai-math/lean/OAI.lean'), 'openai-math'),
                            (dict(module, path='openai-math'), 'openai-math'),
                            (blob('openai-math', mode='120000'), 'openai-math'),
                            (blob('.lake/packages/x/X.lean'), '.lake'), (blob('lakefile.lean/x'), 'lakefile.lean')]:
            gh = OwnerGH()
            gh.trees[HEAD] = (TREE_HEAD, tree() + [extra])
            with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, 'Lean evidence refused: this head tracks ' + re.escape(name) + ' at the root'):
                gate.owner_lean_entries(gh, TREE_HEAD)
        self.assertEqual(set(gate.OWNER_LEAN_RESERVED), {'lakefile.lean', 'openai-math', '.lake'})
        # The same names deeper in the tree are other files.
        gh = OwnerGH()
        gh.trees[HEAD] = (TREE_HEAD, tree() + [blob('docs/lakefile.lean'), blob('research/.lake/x'),
                                               blob('src/openai-math/X.lean')])
        self.assertEqual(gate.owner_lean_binding(gate.owner_lean_entries(gh, TREE_HEAD))['files'],
                         gate.owner_lean_binding(tree())['files'] + 1)

    def test_a_head_that_tracks_a_case_variant_of_a_project_name_is_refused(self):
        # On a checkout that ignores letter case these are lakefile.lean, src/, .lake and so on.
        for extra, shown in [(blob('Lakefile.lean'), 'Lakefile.lean'), (blob('LAKEFILE.TOML'), 'LAKEFILE.TOML'),
                             (blob('Src/ZInQ/X.lean'), 'Src'), (blob('.Lake/packages/x/X.lean'), '.Lake'),
                             (blob('OpenAI-Math/lean/OAI.lean'), 'OpenAI-Math'), (blob('Lean-Toolchain'), 'Lean-Toolchain'),
                             (blob('Lake-Manifest.json'), 'Lake-Manifest.json'), (blob('openai-math.REV'), 'openai-math.REV'),
                             (blob('Comparator/x.lean'), 'Comparator'), (blob('Scripts/lean/x.sh'), 'Scripts'),
                             (blob('scripts/Lean/x.sh'), 'scripts/Lean'), (blob('scripts/LEAN'), 'scripts/LEAN'),
                             (blob('\u017frc/X.lean'), '\u017frc')]:
            gh = OwnerGH()
            gh.trees[HEAD] = (TREE_HEAD, tree() + [extra])
            with self.subTest(name=shown), self.assertRaisesRegex(
                    ValueError, 'Lean evidence refused: this head tracks ' + re.escape(shown) + ', which differs by letter case alone'):
                gate.owner_lean_entries(gh, TREE_HEAD)
        # The same spellings deeper in the tree, and names that only resemble a project name, are other files.
        gh = OwnerGH()
        gh.trees[HEAD] = (TREE_HEAD, tree() + [blob('docs/Lakefile.lean'), blob('research/Src/x'), blob('scripts/Leaner/x'),
                                               blob('Srcs/x'), blob('src/Lakefile.lean'), blob('scripts/lean/Lean')])
        self.assertEqual(gate.owner_lean_binding(gate.owner_lean_entries(gh, TREE_HEAD))['files'],
                         gate.owner_lean_binding(tree())['files'] + 2)
        # The comparison is against the names as the gate spells them, which are in lower case.
        for name in (gate.OWNER_LEAN_RESERVED + gate.OWNER_LEAN_INPUT_FILES + gate.OWNER_LEAN_INPUT_ROOTS):
            self.assertEqual(name, name.casefold())

    def test_no_record_and_records_without_authority(self):
        for comments in ([], [comment('/protocol-b review', 'owner')], [posted(user='author')],
                         [dict(posted(user='author'), updated_at='later')],
                         [dict(posted(), user={'login': 'owner', 'type': 'Bot'})], [dict(posted(), user=None)],
                         [dict(posted(), body=None)]):
            gh = OwnerGH()
            gh.comments = comments
            with self.assertRaisesRegex(ValueError, 'No repository admin has posted'):
                self.read(gh)

    def test_an_edited_admin_record_is_refused_and_no_older_one_stands_in(self):
        for change in ({'updated_at': 'later'}, {'_lastEditedAt': 'now'}, {'_editor': {'login': 'owner'}}):
            with self.subTest(change=change):
                gh = OwnerGH()
                gh.comments = [dict(posted(), **change)]
                with self.assertRaisesRegex(ValueError, 'the newest admin record was edited'):
                    self.read(gh)
                # What the edited record said at first is unknown. An older pass does not apply.
                gh.comments = [posted(), dict(posted(record(status='failed'), ident=32), **change)]
                with self.assertRaisesRegex(ValueError, 'the newest admin record was edited'):
                    self.read(gh)
                gh.comments.append(posted(record(note='rebuilt'), ident=33))
                self.assertEqual(self.read(gh)['comment'], 33)

    def test_the_registered_statement_files_are_hashed_on_the_default_branch(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        self.read(gh)
        self.assertEqual({(path, BASE) for path in TARGET_BLOBS}, {r for r in gh.blob_reads if r[0] in TARGET_BLOBS})
        self.assertTrue(all(ref == HEAD for path, ref in gh.blob_reads if path not in TARGET_BLOBS))
        for path in TARGET_BLOBS:
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.blobs[path] = gh.blobs[path] + b'-- a later edit\n'
            with self.subTest(path=path), self.assertRaisesRegex(
                    ValueError, path + ' on the default branch is not the registered statement file'):
                self.read(gh)
            gh = OwnerGH()
            gh.comments, gh.missing = [posted()], {path}
            with self.subTest(missing=path), self.assertRaisesRegex(ValueError, 'is not the registered statement file'):
                self.read(gh)
            self.assertEqual(gh.tree_reads, [])

    def test_another_writer_can_neither_mask_nor_block_the_admin_record(self):
        gh = OwnerGH()
        gh.comments = [posted(), posted(record(status='failed'), user='author', ident=32),
                       comment(f'/protocol-b lean-evidence {HEAD}\n```json\n' + '[' * 20000 + '\n```', 'author')]
        self.assertEqual(self.read(gh)['comment'], 31)

    def test_an_admin_comment_that_may_have_been_a_record_lets_no_older_one_decide(self):
        def appended(item):
            item.update(body=item['body'] + '\nThis run was withdrawn.', _lastEditedAt='now')

        def never_parsed(item):
            item.update(body=item['body'][:-3])

        def too_long(item):
            item.update(body=item['body'] + ' ' * gate.OWNER_LEAN_LIMIT)

        def put_after_other_text(item):
            item.update(body='Withdrawn.\n' + item['body'], _lastEditedAt='now')

        cases = {'a sentence appended to a record': (appended, 'is not a well-formed record'),
                 'a record that never parsed': (never_parsed, 'is not a well-formed record'),
                 'a record over the size limit': (too_long, 'is not a well-formed record'),
                 'a record edited to follow other text': (put_after_other_text, 'names the command was edited')}
        for name, (change, message) in cases.items():
            gh = OwnerGH()
            newer = posted(record(status='failed'), ident=32)
            change(newer)
            self.assertIsNone(gate.parse_owner_lean_command(newer['body']))
            gh.comments = [posted(), newer]
            with self.subTest(name), self.assertRaisesRegex(ValueError, message):
                self.read(gh)
            # A newer well-formed record decides again.
            gh.comments.append(posted(record(note='rebuilt'), ident=33))
            self.assertEqual(self.read(gh)['comment'], 33)
        # An unedited mention inside other text never was a record. Another writer's comment is
        # skipped whatever it holds, edited or not.
        gh = OwnerGH()
        gh.comments = [posted(), comment('The /protocol-b lean-evidence record above stands.', 'owner'),
                       dict(comment('/protocol-b lean-evidence oops', 'author'), _lastEditedAt='now'),
                       dict(comment('Not /protocol-b lean-evidence at all.', 'author'), _lastEditedAt='now')]
        self.assertEqual(self.read(gh)['comment'], 31)

    def test_one_permission_lookup_per_account_within_a_reading(self):
        gh = OwnerGH()
        gh.comments = [posted()] + [posted(record(note=str(i)), user='author', ident=40 + i) for i in range(5)]
        self.assertEqual(self.read(gh)['comment'], 31)
        self.assertEqual(sorted(gh.permission_reads), ['author', 'owner'])
        # Nothing is kept between readings, so the next one sees a lost role.
        gh.admins.clear()
        with self.assertRaisesRegex(ValueError, 'No repository admin has posted'):
            self.read(gh)
        self.assertEqual(sorted(gh.permission_reads), ['author', 'author', 'owner', 'owner'])

    def test_the_newest_admin_record_decides(self):
        gh = OwnerGH()
        gh.comments = [posted(), posted(record(status='failed'), ident=32)]
        with self.assertRaisesRegex(ValueError, 'status is not passed'):
            self.read(gh)
        gh.comments.append(posted(record(note='rebuilt'), ident=33))
        self.assertEqual(self.read(gh)['comment'], 33)

    def test_the_branch_must_hold_the_current_default_tip(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.main_sha = 'c' * 40
        with self.assertRaisesRegex(ValueError, 'current default-branch tip'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.comparison = {'behind_by': 1, 'merge_base_commit': {'sha': BASE}}
        with self.assertRaisesRegex(ValueError, 'Update the PR branch'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.pr['base']['ref'] = 'release'
        with self.assertRaisesRegex(ValueError, 'current default-branch tip'):
            self.read(gh)
        self.assertEqual(gh.tree_reads, [])

    def test_a_record_survives_a_push_that_changes_no_build_input(self):
        # The record was built at BUILT. The head later gained a README change and a merge of main.
        gh = OwnerGH()
        gh.trees = {HEAD: (TREE_HEAD, edited('README.md', sha='0' * 40)), BUILT: (TREE_BUILT, tree())}
        gh.comments = [posted(record(built_commit=BUILT, built_tree=TREE_BUILT), head=BUILT)]
        got = self.read(gh)
        self.assertEqual((got['attested_head'], got['built_commit'], got['built_tree'], got['head']),
                         (BUILT, BUILT, TREE_BUILT, HEAD))

    def test_a_push_that_changes_a_build_input_voids_the_record(self):
        for path in ('src/ZInQ/HeightBound.lean', 'src/ZInQKernel/Model/A.lean', 'openai-math.rev'):
            gh = OwnerGH()
            gh.trees = {HEAD: (TREE_HEAD, edited(path, sha='0' * 40)), BUILT: (TREE_BUILT, tree())}
            gh.comments = [posted(record(built_commit=BUILT, built_tree=TREE_BUILT), head=BUILT)]
            with self.assertRaisesRegex(ValueError, 'build inputs differ from this head'):
                self.read(gh)

    def test_the_built_commit_is_checked_against_the_repository(self):
        gh = OwnerGH()
        gh.comments = [posted(record(built_commit=BUILT, built_tree=TREE_BUILT))]
        with self.assertRaisesRegex(ValueError, 'cannot be read through this repository'):
            self.read(gh)
        gh.trees[BUILT] = (TREE_BUILT, edited('comparator/challenge.lean', sha='0' * 40))
        with self.assertRaisesRegex(ValueError, 'other build inputs than this head'):
            self.read(gh)
        gh.trees[BUILT] = (TREE_BUILT, tree())
        gh.comments = [posted(record(built_commit=BUILT, built_tree='3' * 40))]
        with self.assertRaisesRegex(ValueError, 'another tree than the record states'):
            self.read(gh)
        gh.comments = [posted(record(built_tree='3' * 40))]
        with self.assertRaisesRegex(ValueError, 'another tree than the record states'):
            self.read(gh)

    def test_a_pin_file_at_the_head_must_match(self):
        gh = OwnerGH()
        gh.comments = [posted(record(pins=dict(record()['pins'], library_commit='d' * 40)))]
        with self.assertRaisesRegex(ValueError, 'pin differs from this head: library_commit'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments, gh.missing = [posted()], {'lean-toolchain'}
        with self.assertRaisesRegex(ValueError, 'this head has no readable lean-toolchain'):
            self.read(gh)

    def test_a_pin_file_at_the_head_must_name_one_value(self):
        for value in (b'main\n', b'c' * 39 + b'\n', b'C' * 40 + b'\n', b'c' * 40 + b'\n' + b'd' * 40 + b'\n', b'\n'):
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.blobs['openai-math.rev'] = value
            with self.subTest(value=value), self.assertRaisesRegex(
                    ValueError, 'Lean evidence refused: openai-math.rev at this head names no single commit'):
                self.read(gh)
        for value in (b'\n', b'two words\n', b'one\ntwo\n', b'-x\n', b'x' * 101 + b'\n'):
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.blobs['lean-toolchain'] = value
            with self.subTest(value=value), self.assertRaisesRegex(
                    ValueError, 'Lean evidence refused: lean-toolchain at this head names no single toolchain'):
                self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.blobs['openai-math.rev'] = b'c' * 40 + b'\r\n'
        self.assertEqual(self.read(gh)['pins'], PINS)

    def test_the_pin_files_on_the_default_branch_each_name_one_value(self):
        blobs = {path: (ROOT / path).read_bytes() for path in gate.OWNER_LEAN_PIN_FILES.values()}

        class Head:
            @staticmethod
            def blob(path, ref):
                return blobs[path]

        self.assertEqual(set(gate.owner_lean_pins(Head, HEAD)), {'library_commit', 'toolchain'})
        self.assertTrue(set(gate.OWNER_LEAN_PIN_FILES.values()) <= set(gate.OWNER_LEAN_INPUT_FILES))


class OutsideAdmission(unittest.TestCase):
    """An unattended request has no evidence to offer, so it stops before a reservation or a triage call."""

    @staticmethod
    def touching():
        moved = outside_file('docs/notes/Old.lean')
        moved.update(status='renamed', previous_filename='src/ZInQ/Old.lean')
        return {'a document under a bound folder': outside_file('src/README.md'),
                'a proof module': outside_file('src/ZInQ/HeightBound.lean', 'theorem t : True := trivial',
                                               'theorem t : True := by trivial'),
                'a comparator file': outside_file('comparator/challenge.lean'),
                'the library pin': outside_file('openai-math.rev'),
                'a rename out of a bound folder': moved}

    def test_the_mechanical_screen_stops_the_lane(self):
        for name, item in self.touching().items():
            with self.subTest(name):
                result = gate.outside_screen(outside_pr(), [item], True, [], NOW)
                self.assertEqual((result['allowed'], result['reason']), (False, 'lean_owner_evidence'))
                self.assertIn('/protocol-b lean-evidence', result['detail'])
                self.assertIn("a collaborator's /protocol-b review", result['detail'])
        self.assertTrue(gate.outside_screen(outside_pr(), [outside_file()], True, [], NOW)['allowed'])
        # A bound path that was protected before keeps the reason it had.
        for path in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'scripts/lean/verify.sh'):
            result = gate.outside_screen(outside_pr(), [outside_file(path)], True, [], NOW)
            self.assertEqual((result['allowed'], result['reason']), (False, 'protected_path'), path)

    def test_no_slot_is_reserved_and_no_triage_model_is_called(self):
        for name, item in self.touching().items():
            with self.subTest(name):
                reserve, update, provider, refresh = Mock(), Mock(), Mock(), Mock()
                result = gate.outside_admit(candidate(), [item], True, [], NOW, [], reserve=reserve, update=update,
                                            provider=provider, refresh=refresh)
                self.assertEqual((result['stage'], result['full_review'], result['screen']['reason']),
                                 ('mechanical', False, 'lean_owner_evidence'))
                for callback in (reserve, update, provider, refresh):
                    callback.assert_not_called()
        # Control: an unrelated small documentation change still reserves one slot and makes one triage call.
        pr = candidate()
        reserve, update = Mock(return_value={'check': 201}), Mock()
        provider, refresh = Mock(return_value=response()), Mock(return_value=(copy.deepcopy(pr), True, True))
        result = gate.outside_admit(pr, [outside_file()], True, [], NOW, [], reserve=reserve, update=update,
                                    provider=provider, refresh=refresh)
        self.assertTrue(result['full_review'])
        self.assertEqual((reserve.call_count, provider.call_count), (1, 1))

    def test_the_real_entry_point_spends_nothing_and_says_why(self):
        harness = outside_runtime.Runtime('test_actual_admission_entry_point_spends_only_after_all_screens')
        for name, item in self.touching().items():
            with self.subTest(name), patch.object(gate, 'outside_reservations') as history:
                result, provider_calls, _ = harness.admission(files=[item])
                self.assertEqual((provider_calls, result['full_review'], result['screen']['reason']),
                                 (0, False, 'lean_owner_evidence'))
                final = harness.write_calls[-1].args[3]['output']
                self.assertIn('Unattended review not admitted', final['summary'])
                self.assertIn('/protocol-b lean-evidence', json.loads(final['text'])['screen']['detail'])
        result, provider_calls, _ = harness.admission()
        self.assertEqual((provider_calls, result['full_review']), (1, True))


class Lane(unittest.TestCase):
    def test_touching_a_bound_path_is_what_selects_the_lane(self):
        for path in ('src/ZInQ/A.lean', 'src/README.md', 'comparator/challenge.lean', 'scripts/lean/verify.sh',
                     'lakefile.lean', 'openai-math/lean/OAI.lean', 'openai-math', '.lake/packages/x/X.lean',
                     # A file that takes the place of a bound folder.
                     'src', 'comparator', 'scripts/lean') + ROOT_FILES:
            with self.subTest(path=path):
                self.assertTrue(gate.owner_lean_touched([changed('README.md'), changed(path)]))
                self.assertTrue(gate.owner_lean_touched([changed(path, status='added')]))
                self.assertTrue(gate.owner_lean_touched([changed(path, status='removed')]))
                # Either side of a rename.
                self.assertTrue(gate.owner_lean_touched([changed('docs/Moved.lean', previous_filename=path, status='renamed')]))
                self.assertTrue(gate.owner_lean_touched([changed(path, previous_filename='docs/Old.lean', status='renamed')]))
        for path in ('README.md', 'srcs/A.lean', 'src.md', 'scripts/other.py', 'scripts/leaner/x.py', 'scripts/lean.py',
                     'docs/src/A.lean', 'docs/lakefile.toml', 'openai-math.rev.md', 'lean/ZInQ/A.lean',
                     'ZInQKernel/A.lean', 'qualitative/proof/A.lean', 'docs/research-review/lean-targets/x/A.lean'):
            self.assertFalse(gate.owner_lean_touched([changed(path)]), path)
        self.assertFalse(gate.owner_lean_touched([]))
        # Letter case does not take a path out of the lane. Such a head is then refused by its tree.
        for path in ('Lakefile.lean', 'LAKEFILE.TOML', 'Src/ZInQ/A.lean', 'SRC', '.Lake/x', 'OpenAI-Math/lean/OAI.lean',
                     'Lean-Toolchain', 'scripts/Lean/verify.sh', 'Scripts/lean/verify.sh', 'COMPARATOR/x.lean',
                     '\u017frc/A.lean',
                     # scripts/ is bound only below scripts/lean/, and every later head with such a folder is refused.
                     'Scripts/other.py', 'SCRIPTS/x/y.py', 'Scripts'):
            with self.subTest(path=path):
                self.assertTrue(gate.owner_lean_touched([changed(path, status='added')]))
                self.assertTrue(gate.owner_lean_touched([changed('docs/a.md', previous_filename=path, status='renamed')]))
        for path in ('Srcs/A.lean', 'scripts/Other.py', 'docs/Scripts/other.py', 'Scriptss/x.py', 'docs/Lakefile.lean',
                     'SRC.md'):
            self.assertFalse(gate.owner_lean_touched([changed(path)]), path)

    def test_other_pull_requests_are_untouched(self):
        gh = OwnerGH(files=[changed('p.tex')])
        seen = []
        _, app, errors, state = run_pipeline(gh, provider=lambda reviewer: seen.append(reviewer.input) or report())
        self.assertEqual((errors, len(seen), gh.tree_reads), ([], 2, []))
        self.assertTrue(all('lean_owner_evidence' not in item for item in seen))
        self.assertNotIn('owner_lean_evidence', state)
        self.assertNotIn('owner-attested', app.final['output']['summary'])
        self.assertIsNone(json.loads(gate.decision_text(state, state['reports'], []))['owner_lean_provenance'])

    def test_no_model_is_called_without_a_valid_record(self):
        cases = [([], 'No repository admin has posted'),
                 ([posted(user='author')], 'No repository admin has posted'),
                 ([posted(record(status='failed'))], 'status is not passed'),
                 ([posted(record(gate.owner_lean_binding(edited('scripts/lean/verify.sh', sha='0' * 40))))], 'build inputs differ'),
                 # A record made for the layout before the move to the root.
                 ([posted(record(schema='lean-evidence/v1'))], 'schema is not lean-evidence/v2')]
        for comments, reason in cases:
            gh = OwnerGH()
            gh.comments = comments
            provider = Mock(side_effect=AssertionError('No review before evidence'))
            with self.subTest(reason=reason), patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
                _, app, _, state = run_pipeline(gh, provider=provider)
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'action_required')
                self.assertIn('awaits owner-attested build evidence', state['summary'])
                self.assertIn('No model was called', state['summary'])
                self.assertIn(reason, state['summary'])
                self.assertEqual(gh.merge_requests, [])

    def test_a_valid_record_reaches_both_reviewers_and_the_summary(self):
        gh = OwnerGH(files=[changed('src/ZInQ/HeightBound.lean'), changed('README.md')])
        gh.comments = [posted()]
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence'])
            self.assertIn('owner-attested evidence', reviewer.instructions)
            self.assertIn('registered statement file', reviewer.instructions)
            self.assertIn('Review every changed file under the ordinary rules, in full', reviewer.instructions)
            for retired in ('reduced_scope', 'exact_sources'):
                self.assertNotIn(retired, reviewer.input['lean_owner_evidence'])
            self.assertNotIn('EVERY changed Lean hunk', reviewer.instructions)
            self.assertNotIn('lean_kernel_evidence', reviewer.input)
            # The record is an ordinary comment, so a reviewer covers it by reading the discussion.
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(errors, [])
        self.assertEqual(len(seen), 2)
        self.assertEqual(seen[0], seen[1])
        self.assertEqual(seen[0]['record'], record())
        self.assertEqual(state['review_profile']['name'], 'full')
        self.assertEqual(app.final['conclusion'], 'success')
        summary = app.final['output']['summary']
        self.assertNotIn('Proof modules were kernel-checked', summary)
        for limit in gate.OWNER_LEAN_LIMITS:
            self.assertIn(limit, summary)
        self.assertIn('con-leche, SHA-256 ' + TOOLS['con-leche'], summary)
        self.assertIn("the clean verifier's Mathlib commit " + MATHLIB, summary)
        for text in ('an owner-attested local build, not a hosted CI run', 'Admin owner posted the record',
                     'issuecomment-31', 'The gate cannot check that the run happened or was isolated',
                     'accepted as pinned and unreviewed', NAME, 'library ' + 'c' * 40, 'toolchain leanprover/lean4:v4.34.1',
                     'The command names head ' + HEAD, 'built commit ' + HEAD,
                     'when the default branch was at ' + BASE, "the admin's acceptance of the pins it names"):
            self.assertIn(text, summary)
        stored = json.loads(gate.decision_text(state, state['reports'], []))['owner_lean_provenance']
        self.assertEqual((stored['admin'], stored['comment'], stored['built_commit']), ('owner', 31, HEAD))
        self.assertEqual((stored['attested_head'], stored['base_at_run'], stored['pins']), (HEAD, BASE, PINS))
        self.assertEqual(stored['input_binding'], gate.owner_lean_binding(tree()))
        self.assertNotIn('record', stored)
        self.assertEqual(stored['limits'], list(gate.OWNER_LEAN_LIMITS))
        self.assertEqual((stored['tools_sha256'], stored['clean_mathlib_commit']), (TOOLS, MATHLIB))

    def test_the_record_is_discussion_that_a_review_must_cover(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        self.assertEqual(len(gate.history_coverage(gate.history(gh, gh.pr)[0])), 1)
        _, app, errors, state = run_pipeline(gh, provider=lambda reviewer: report())
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertEqual(gh.merge_requests, [])

    def test_an_admin_override_still_needs_the_record(self):
        for ready in (False, True):
            gh = OwnerGH()
            gh.admins.add('collaborator')
            app = FakeApp()
            pair = {'astra': envelope(), 'fable': envelope('fable', complete=False, review=report(
                scope_complete=False, not_reviewed=['Interrupted before inspection']))}
            app.prior(pair)
            item = gate.review_scope_item(pair['fable'])['id']
            order = comment('/protocol-b override ' + HEAD + ' ' + item + ' accept incomplete scope', 'collaborator')
            gh.comments = [report_comment(v) for v in pair.values()] + ([posted()] if ready else []) + [order]
            provider = Mock(side_effect=AssertionError('No model during override'))
            with self.subTest(ready=ready):
                _, app, errors, state = run_pipeline(gh, app, provider=provider, event={
                    'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}})
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'success' if ready else 'action_required')
                if ready:
                    self.assertEqual(errors, [])
                    self.assertIn('an owner-attested local build', app.final['output']['summary'])
                    said = [p['body'] for p in gh.posts if p['body'].startswith('Accepted by collaborator override')]
                    self.assertEqual(len(said), 1)
                    self.assertIn(gate.owner_lean_disclosure(state['owner_lean_evidence']), said[0])
                else:
                    self.assertIn('awaits owner-attested build evidence', state['summary'])

    def test_the_instruction_names_what_stays_in_scope(self):
        text = gate.OWNER_LEAN_REVIEW_INSTRUCTION
        for phrase in ('never as a hosted CI', 'docs/research-review/lean-targets/', 'Check the axioms',
                       'No hosted runner configured for this repository builds that project',
                       'Review every changed file under the ordinary rules, in full',
                       'The record removes no file of this PR from the required scope',
                       'every changed Lean file. Read each changed hunk, proof bodies too',
                       'with the earlier side of a renamed or removed file',
                       'inspect it for execution and environment effects',
                       'Other declarations in the built modules were only compiled',
                       'does not fix the meaning of any other theorem the project states',
                       'a bound file is not thereby a checked file',
                       'Outside the required scope: the source of the pinned fetched library, and nothing else',
                       'accepts it as pinned and unreviewed', 'A changed pin is still a changed file', 'blocks as usual'):
            self.assertIn(phrase, text)
        for phrase in ('reduced_scope', 'exact_sources', 'qualitative/', 'ThirdParty/', 'ZInQKernel/', 'lean/ZInQ/',
                       'Do not set scope_complete to false', 'modules that the record covers',
                       'which no GitHub-hosted job builds'):
            self.assertNotIn(phrase, text)
        for text in (gate.OWNER_LEAN_LANE_NAMES, gate.OWNER_LEAN_REVIEW_INSTRUCTION):
            for name in gate.OWNER_LEAN_INPUT_ROOTS + gate.OWNER_LEAN_INPUT_FILES:
                self.assertIn(name, text)

    def test_the_record_takes_no_changed_file_out_of_the_review(self):
        files = [changed('src/ZInQ/HeightBound.lean'), changed('comparator/challenge.lean'),
                 changed('src/ZInQ/Old.lean', status='removed'), changed('scripts/lean/verify.sh'),
                 changed('src/README.md'), changed('lakefile.toml'), changed('docs/x.md'),
                 changed('src/ZInQ/Moved.lean', previous_filename='src/ZInQKernel/Moved.lean', status='renamed')]
        # The head has the file that was moved. The fixture's base has what the list says changed.
        head = tree() + [blob('src/ZInQ/Moved.lean')]
        gh = OwnerGH(files=files)
        gh.trees[HEAD] = (TREE_HEAD, head)
        gh.comments = [posted(record(gate.owner_lean_binding(head)))]
        seen = []

        def provider(reviewer):
            seen.append(([item['filename'] for item in reviewer.input['files']],
                         all(item.get('patch') for item in reviewer.input['files'])))
            self.assertFalse(hasattr(reviewer, 'withheld'))
            for retired in ('reduced_scope', 'exact_sources'):
                self.assertNotIn(retired, reviewer.input['lean_owner_evidence'])
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual((errors, seen), ([], [([item['filename'] for item in files], True)] * 2))
        # A pull request in this lane is never the retired Lean profile, so nothing shortens its review.
        self.assertEqual(state['review_profile']['name'], 'full')
        stored = json.loads(gate.decision_text(state, state['reports'], []))['owner_lean_provenance']
        for retired in ('reduced_scope', 'exact_sources'):
            self.assertNotIn(retired, stored)

    def test_a_head_that_tracks_a_reserved_name_gets_no_review(self):
        gh = OwnerGH(files=[changed('lakefile.lean', status='added')])
        gh.trees[HEAD] = (TREE_HEAD, tree() + [blob('lakefile.lean')])
        gh.comments = [posted()]
        provider = Mock(side_effect=AssertionError('No review before evidence'))
        with patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
            _, app, _, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertIn('awaits owner-attested build evidence', state['summary'])
        self.assertIn('this head tracks lakefile.lean at the root', state['summary'])
        self.assertEqual(gh.merge_requests, [])

    def test_no_model_is_called_until_the_other_required_checks_have_passed(self):
        for status, conclusion in (('in_progress', None), ('queued', None)):
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.check_runs[0].update(status=status, conclusion=conclusion)
            provider = Mock(side_effect=AssertionError('No review before the checks'))
            with self.subTest(status=status), patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
                _, app, _, state = run_pipeline(gh, provider=provider)
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'action_required')
                self.assertIn('waits until every other required check has passed', state['summary'])
                self.assertIn('No model was called', state['summary'])
                self.assertEqual((state.get('paid_rounds'), gh.merge_requests), (0, []))


SRC, OLD = 'src/ZInQ/HeightBound.lean', '0' * 40


class ChangedFiles(unittest.TestCase):
    """What the list of changed files says of the Lean project, against the two commits."""
    REFUSAL = 'the files listed for the Lean project are not the difference between the base and this head'

    def gh(self, files, base):
        gh = OwnerGH(files=files)
        gh.trees[BASE] = (TREE_BASE, base)
        return gh

    def compare(self, gh):
        return gate.owner_lean_changed_files(gh, HEAD, BASE, gh.pages('/pulls/1/files'))

    def same(self, files, base, changed_count=0, removed=0):
        self.assertEqual(self.compare(self.gh(files, base)),
                         {'head': HEAD, 'base': BASE, 'changed': changed_count, 'removed': removed})

    def refused(self, files, base, reason=None):
        gh = self.gh(files, base)
        with self.assertRaisesRegex(ValueError, reason or self.REFUSAL):
            self.compare(gh)
        return gh

    def test_the_listed_files_must_be_the_difference_between_base_and_head(self):
        base = edited(SRC, sha=OLD)
        gh = self.gh([changed(SRC), changed('README.md')], base)
        self.assertEqual(self.compare(gh), {'head': HEAD, 'base': BASE, 'changed': 1, 'removed': 0})
        # Both commits were listed: the root and each bound folder, twice.
        self.assertEqual(len(gh.tree_reads), 2 * 5)
        self.assertEqual({'/git/trees/' + TREE_HEAD, '/git/trees/' + TREE_BASE} - set(gh.tree_reads), set())
        # A list read for another head, with as many files: it names a file this head does
        # not change and leaves out the one it does.
        for files in ([changed('src/README.md')], [changed('comparator/challenge.lean')], [changed('lean-toolchain')],
                      # It lacks the file this head changes, or names one more.
                      [changed('README.md')], [changed(SRC), changed('src/README.md')],
                      # A path this head does not have.
                      [changed('src/Ghost.lean', status='added')],
                      [changed(SRC), changed('src/Ghost.lean', status='added')],
                      # The same file under a name that differs by letter case.
                      [changed('Src/ZInQ/HeightBound.lean')]):
            with self.subTest(files=[item['filename'] for item in files]):
                self.refused(files, base)

    def test_every_bound_folder_and_root_file_is_compared(self):
        for path in ('src/README.md', 'src/ZInQKernel/Model/A.lean', 'comparator/challenge.lean',
                     'scripts/lean/verify.sh', 'scripts/lean/inputs.sha256') + ROOT_FILES:
            with self.subTest(path=path):
                base = edited(path, sha=OLD)
                self.same([changed(path)], base, 1)
                self.refused([changed('README.md')], base)
                self.refused([changed(SRC)], base)
        # A file outside the Lean project is not compared, whatever the list says of it.
        self.same([changed('docs/x.md')], edited('scripts/other.py', sha=OLD))
        self.same([changed('scripts/other.py'), changed('research/Ghost.md', status='removed')], tree())

    def test_a_new_file_must_be_listed(self):
        base = without('src/README.md')
        self.same([changed('src/README.md', status='added')], base, 1)
        self.refused([changed('README.md')], base)
        self.refused([changed(SRC)], base)

    def test_a_change_of_mode_alone_is_a_difference(self):
        path = 'scripts/lean/verify.sh'
        base = edited(path, mode='100644')
        self.same([changed(path, status='changed')], base, 1)
        self.refused([changed('README.md')], base)

    def test_the_removed_files_must_be_the_ones_the_base_has_and_the_head_lacks(self):
        prior = 'src/ZInQ/Prior.lean'
        base = tree() + [blob(prior)]
        # A removed row, or the earlier name of a file that was moved out of the project.
        self.same([changed(prior, status='removed')], base, 0, 1)
        self.same([changed('docs/Prior.lean', status='renamed', previous_filename=prior)], base, 0, 1)
        # No row for it at all, and the same number of rows.
        self.refused([changed('README.md')], base)
        # A removal the trees do not show: the path was never there, or the head still has it.
        self.refused([changed(prior, status='removed'), changed('src/Never.lean', status='removed')], base)
        self.refused([changed(prior, status='removed'), changed('src/README.md', status='removed')], base)
        self.refused([changed('src/Never.lean', status='removed')], base)
        # A removal listed twice.
        self.refused([changed(prior, status='removed'), changed(prior, status='removed')], base)
        # A move inside the project: one renamed row says where the file was.
        moved = without(SRC) + [blob(prior)]
        self.same([changed(SRC, status='renamed', previous_filename=prior)], moved, 1, 1)
        # The destination with the old path left out. The removal would go unseen.
        self.refused([changed(SRC, status='added')], moved)
        # The old path with the destination left out.
        self.refused([changed(prior, status='removed')], moved)
        # A move into the project from outside it removes nothing there.
        self.same([changed(SRC, status='renamed', previous_filename='docs/Old.lean')], without(SRC), 1)
        # A copy keeps its source, so its earlier name is no removal.
        self.same([changed('src/README.md', status='copied', previous_filename=SRC)], without('src/README.md'), 1)
        self.refused([changed('src/README.md', status='copied', previous_filename=SRC), changed(SRC, status='removed')],
                     without('src/README.md'))

    def test_a_file_listed_twice_is_refused_before_any_tree_is_read(self):
        gh = self.refused([changed(SRC), changed(SRC)], edited(SRC, sha=OLD),
                          'a file of the Lean project is listed twice')
        self.assertEqual(gh.tree_reads, [])

    def test_a_listed_file_must_have_the_content_this_head_has(self):
        reason = 'does not have the content this head has'
        base = edited(SRC, sha=OLD)
        # The same paths, read for a head where the file had other content.
        self.refused([changed(SRC, sha='7' * 40)], base, reason)
        self.refused([changed(SRC, sha=OLD)], base, reason)
        self.refused([changed(SRC, sha=None)], base, reason)
        # A file outside the project is not compared that way.
        self.same([changed(SRC), changed('README.md', sha='7' * 40)], base, 1)

    def test_a_base_that_cannot_be_listed_is_refused(self):
        reason = 'could not be listed at the base of this pull request'
        self.refused([changed(SRC)], edited(SRC, sha=OLD) + [blob('lakefile.lean')], reason)
        self.refused([changed(SRC)], without('lean-toolchain'), reason)
        gh = self.gh([changed(SRC)], edited(SRC, sha=OLD))
        gh.truncated.add(gh.folder_id(TREE_BASE, 'src'))
        with self.assertRaisesRegex(ValueError, reason + '. Incomplete source tree'):
            self.compare(gh)

    def test_a_list_that_is_not_the_difference_stops_the_review_before_any_model(self):
        # The record is valid for this head. The list is one for another head, with as many files.
        for files in ([changed('src/README.md')], [changed(SRC, sha='7' * 40)]):
            gh = self.gh(files, edited(SRC, sha=OLD))
            gh.comments = [posted()]
            provider = Mock(side_effect=AssertionError('No review'))
            with patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
                _, app, _, state = run_pipeline(gh, provider=provider)
            provider.assert_not_called()
            self.assertEqual(app.final['conclusion'], 'action_required')
            self.assertIn('could not match the changed files listed for the Lean project', state['summary'])
            self.assertIn('No model was called', state['summary'])
            self.assertIn('Incomplete changed files for Lean evidence', state['summary'])
            self.assertEqual(gh.merge_requests, [])

    def test_an_override_does_not_pass_a_list_that_is_not_the_difference(self):
        # The override of test_an_admin_override_still_needs_the_record, which succeeds on a true list.
        for files, passes in (([changed(SRC)], True), ([changed('src/README.md')], False)):
            gh = self.gh(files, edited(SRC, sha=OLD))
            gh.admins.add('collaborator')
            app = FakeApp()
            pair = {'astra': envelope(), 'fable': envelope('fable', complete=False, review=report(
                scope_complete=False, not_reviewed=['Interrupted before inspection']))}
            app.prior(pair)
            item = gate.review_scope_item(pair['fable'])['id']
            order = comment('/protocol-b override ' + HEAD + ' ' + item + ' accept incomplete scope', 'collaborator')
            gh.comments = [report_comment(v) for v in pair.values()] + [posted(), order]
            provider = Mock(side_effect=AssertionError('No model during override'))
            with self.subTest(passes=passes):
                _, app, errors, state = run_pipeline(gh, app, provider=provider, event={
                    'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}})
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'success' if passes else 'action_required')
                said = [p['body'] for p in gh.posts if p['body'].startswith('Accepted by collaborator override')]
                self.assertEqual(len(said), 1 if passes else 0)
                if not passes:
                    self.assertIn('could not match the changed files listed for the Lean project', state['summary'])
                    self.assertEqual(gh.merge_requests, [])

    def test_a_read_that_github_refuses_during_the_comparison_ends_the_run_before_any_model(self):
        gh = gh_with_record()
        original = gh.call

        def call(path, method='GET', data=None):
            if path == '/git/commits/' + BASE:
                raise gate.RequestError({'status': 502, 'path': path})
            return original(path, method, data)

        gh.call = call
        provider = Mock(side_effect=AssertionError('No review'))
        with patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
            _, app, errors, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertTrue(errors)
        self.assertNotEqual((app.final or {}).get('conclusion'), 'success')
        self.assertEqual(gh.merge_requests, [])

    def test_a_list_that_is_the_difference_goes_on_to_both_reviewers(self):
        gh = self.gh([changed(SRC), changed('README.md')], edited(SRC, sha=OLD))
        gh.comments = [posted()]
        seen = []
        _, app, errors, state = run_pipeline(gh, provider=lambda reviewer: seen.append(reviewer) or reading(reviewer))
        self.assertEqual((errors, len(seen)), ([], 2))
        self.assertEqual(app.final['conclusion'], 'success')


def accepted(gh, lane=True, **extra):
    """The saved decision of a review that accepted this head, on the record now posted if it is in the lane."""
    reports = {family: envelope(family) for family in gate.MODELS}
    digest = gate.passage_digest(sorted(gate.history_coverage(gate.history(gh, gh.pr)[0])))
    for item in reports.values():
        item['history_digest'] = digest
    saved = {'schema': 'protocol-b-decisions/v1', 'number': 1, 'head': HEAD, 'policy_ref': BASE, 'reports': reports,
             'review_round': {'number': 1, 'started': True, 'run': '1', 'attempt': '1', 'trigger': 'command'}}
    if lane:
        evidence = gate.owner_lean_evidence(gh, gh.pr, gh.comments)
        saved['owner_lean_provenance'] = gate.owner_lean_provenance({'owner_lean_evidence': evidence})
    return {**saved, **extra}


def gh_with_record():
    gh = OwnerGH()
    gh.comments = [posted()]
    return gh


def reading(reviewer):
    reviewer.history_read = True
    return report()


# Each of these leaves the discussion text as it was, so only a fresh reading of the record sees it.
def edit_in_place(gh):
    gh.comments[0]['_lastEditedAt'] = 'now'


def lose_the_role(gh):
    gh.admins.clear()


def move_the_default_branch(gh):
    gh.main_sha = 'c' * 40


def change_a_registered_statement(gh):
    path = next(iter(TARGET_BLOBS))
    gh.blobs[path] = gh.blobs[path] + b'-- edited\n'


LATER = {'the newest admin record was edited': edit_in_place,
         'No repository admin has posted': lose_the_role,
         'current default-branch tip': move_the_default_branch,
         'is not the registered statement file': change_a_registered_statement}


class Withdrawals:
    """What the App writes when a reading fails where a merge was asked for."""

    def __init__(self):
        self.writes = []

    def call(self, path, method='GET', data=None):
        if method != 'PATCH' or not path.startswith('/check-runs/'):
            raise AssertionError(('App-token unexpected operation', path, method))
        self.writes.append((int(path.rsplit('/', 1)[1]), copy.deepcopy(data)))
        return {}


class Freshness(unittest.TestCase):
    """An acceptance is decided, published, reused and merged on only while its record still holds."""

    def test_a_saved_identity_equals_a_fresh_reading_of_the_same_record(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = json.loads(json.dumps(accepted(gh)))['owner_lean_provenance']
        self.assertEqual(gate.owner_lean_recheck(gh, gh.pr, saved)['comment'], 31)
        self.assertEqual(set(saved), set(gate.OWNER_LEAN_IDENTITY) | {'comment_url', 'limits'})
        # A newer valid record is another record, even when it reports the same build.
        gh.comments.append(posted(record(note='posted again'), ident=32))
        with self.assertRaisesRegex(ValueError, 'no longer holds. The newest admin record is another one'):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        gh.comments[-1] = posted(record(status='failed'), ident=32)
        with self.assertRaisesRegex(ValueError, 'no longer holds. Lean evidence refused: status is not passed'):
            gate.owner_lean_recheck(gh, gh.pr, saved)

    def test_a_decision_and_its_pull_request_must_agree_on_the_lane(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = accepted(gh)['owner_lean_provenance']
        with self.assertRaisesRegex(ValueError, 'records no Lean evidence for a change to the Lean project'):
            gate.owner_lean_recheck(gh, gh.pr, None)
        gh.pr['changed_files'] = 2
        with self.assertRaisesRegex(gate.OwnerLeanChanged, 'GitHub omitted changed files'):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        gh.pr['changed_files'] = 1
        with patch.object(gh, 'pages', side_effect=ValueError('Pagination limit reached; no partial review is allowed')), \
                self.assertRaisesRegex(gate.OwnerLeanChanged, 'could not be listed in full.*Pagination limit reached'):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        # A request that GitHub refuses still decides nothing.
        with patch.object(gh, 'pages', side_effect=gate.RequestError({'status': 502, 'path': '/pulls/1/files'})), \
                self.assertRaises(gate.RequestError):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        other = OwnerGH(files=[changed('p.tex')])
        self.assertIsNone(gate.owner_lean_recheck(other, other.pr, None))
        with self.assertRaisesRegex(ValueError, 'changes nothing of the Lean project'):
            gate.owner_lean_recheck(other, other.pr, saved)
        self.assertEqual(other.tree_reads, [])

    def test_a_change_while_the_reviewers_run_ends_the_acceptance(self):
        for reason, change in LATER.items():
            gh = OwnerGH()
            gh.comments = [posted()]
            calls = []

            def provider(reviewer):
                calls.append(reviewer)
                if len(calls) == 2:
                    change(gh)
                return reading(reviewer)

            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, provider=provider, mode='live')
                self.assertEqual(len(calls), 2)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn('The Lean evidence this acceptance used no longer holds', app.final['output']['summary'])
                self.assertIn(reason, app.final['output']['summary'])
                self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_a_change_between_the_decision_and_publication_ends_the_acceptance(self):
        publish = gate.publish
        for reason, change in LATER.items():
            for override in (False, True):
                gh = OwnerGH().review_check_passed()
                app, event = FakeApp(), None
                gh.comments = [posted()]
                if override:
                    gh.admins.add('collaborator')
                    pair = {'astra': envelope(), 'fable': envelope('fable', complete=False, review=report(
                        scope_complete=False, not_reviewed=['Interrupted before inspection']))}
                    app.prior(pair)
                    order = comment('/protocol-b override ' + HEAD + ' ' + gate.review_scope_item(pair['fable'])['id']
                                    + ' accept incomplete scope', 'collaborator')
                    gh.comments = [report_comment(v) for v in pair.values()] + [posted(), order]
                    event = {'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}}
                    if change is edit_in_place:
                        change = lambda g: g.comments[2].update(_lastEditedAt='now')
                    if change is lose_the_role:
                        # The override's own author keeps the role. Only the record's author loses it.
                        change = lambda g: g.admins.discard('owner')

                def later():
                    change(gh)
                    return publish()

                with self.subTest(reason=reason, override=override), patch.object(gate, 'publish', side_effect=later):
                    # The saved reports of the override fixture carry the test check's name.
                    _, app, errors, state = run_pipeline(gh, app, provider=reading, event=event,
                                                         mode='test' if override else 'live')
                    self.assertEqual(state['conclusion'], 'failure')
                    self.assertEqual(app.final['conclusion'], 'failure')
                    summary = app.final['output']['summary']
                    self.assertTrue(summary.startswith('The Lean evidence this acceptance used no longer holds. '), summary[:200])
                    self.assertIn(reason, summary)
                    self.assertIn('; no acceptance.', summary)
                    self.assertIn(reason, state['owner_lean_stale'])
                    self.assertEqual(gh.merge_requests, [])
                    self.assertEqual(gh.dispatches, [])
                    shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
                    self.assertEqual(len(shown), 1)
                    self.assertIn('## Review requirement not met', shown[0])
                    self.assertIn(state['owner_lean_stale'], shown[0])

    def test_a_saved_decision_is_left_in_force_only_while_its_record_holds(self):
        def saved_review(gh):
            app = FakeApp()
            app.checks[5] = {'id': 5, 'name': 'Protocol B / test review', 'head_sha': HEAD, 'status': 'completed',
                             'conclusion': 'success', 'app': {'id': APP_ID},
                             'output': {'text': json.dumps(accepted(gh))}}
            return app

        gh = OwnerGH()
        gh.comments = [posted()]
        provider = Mock(side_effect=AssertionError('A saved decision calls no model'))
        _, app, errors, state = run_pipeline(gh, saved_review(gh), provider=provider)
        self.assertEqual((errors, state, app.created), ([], None, []))
        for reason, change in LATER.items():
            gh = OwnerGH()
            gh.comments = [posted()]
            app = saved_review(gh)
            change(gh)
            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, app, provider=provider)
                provider.assert_not_called()
                self.assertEqual(len(app.created), 1)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn('The Lean evidence this acceptance used no longer holds', state['summary'])
                self.assertIn(reason, state['summary'])

    def test_a_decision_of_a_retired_rule_is_not_reused(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = accepted(gh)['owner_lean_provenance']
        self.assertEqual(gate.owner_lean_recheck(gh, gh.pr, saved)['comment'], 31)
        # The exact-copy rule left some changed files unread.
        copies = dict(saved, exact_sources={'rule': 'new-exact-copy/v1', 'files': ['src/README.md']})
        with self.assertRaisesRegex(gate.OwnerLeanChanged, 'made under a retired rule that left some changed files unread'):
            gate.owner_lean_recheck(gh, gh.pr, copies)
        # A decision saved before the move to the root names other inputs and pins.
        before = dict(saved, input_binding={'roots': ['qualitative/'], 'excluded': [], 'files': 11, 'sha256': '0' * 64},
                      pins=dict(saved['pins'], fork_commit='f' * 40, input_list_sha256='1' * 64))
        with self.assertRaisesRegex(gate.OwnerLeanChanged, 'The newest admin record is another one'):
            gate.owner_lean_recheck(gh, gh.pr, before)

    def test_a_saved_decision_of_a_retired_rule_is_not_left_in_force(self):
        def saved_review(gh, change):
            decision = accepted(gh)
            change(decision['owner_lean_provenance'])
            app = FakeApp()
            app.checks[5] = {'id': 5, 'name': 'Protocol B / test review', 'head_sha': HEAD, 'status': 'completed',
                             'conclusion': 'success', 'app': {'id': APP_ID},
                             'output': {'text': json.dumps(decision)}}
            return app

        cases = {'made under a retired rule that left some changed files unread':
                 lambda saved: saved.update(exact_sources={'rule': 'new-exact-copy/v1', 'files': ['src/README.md']}),
                 'The newest admin record is another one':
                 lambda saved: saved.update(input_binding={'roots': ['qualitative/'], 'excluded': [], 'files': 11,
                                                           'sha256': '0' * 64})}
        provider = Mock(side_effect=AssertionError('A saved decision calls no model'))
        for reason, change in cases.items():
            gh = OwnerGH()
            gh.comments = [posted()]
            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, saved_review(gh, change), provider=provider)
                provider.assert_not_called()
                self.assertEqual(len(app.created), 1)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn(reason, state['summary'])
                self.assertEqual(gh.merge_requests, [])

    def test_a_later_override_of_an_incomplete_review_is_read_again_too(self):
        """The saved decision is the completed review. The check in force can be a later override."""
        name = 'Protocol B / test review'

        def fixture(conclusion='success', **newer):
            gh = OwnerGH()
            gh.comments = [posted()]
            app = FakeApp()
            later = accepted(gh)
            for item in later['reports'].values():
                item['complete'] = False
            later.update(newer)
            for ident, value, result in ((5, accepted(gh), 'success'), (6, later, conclusion)):
                app.checks[ident] = {'id': ident, 'name': name, 'head_sha': HEAD, 'status': 'completed',
                                     'conclusion': result, 'app': {'id': APP_ID},
                                     'output': {'text': json.dumps(value)}}
            with patch.dict(os.environ, {'APP_ID': str(APP_ID), 'GITHUB_SHA': BASE}):
                spend = gate.review_spend_history(gh, app, gh.pr, name, BASE)
            self.assertEqual((spend['completed_check']['id'], spend['newest_check']['id']), (5, 6))
            return gh, app

        provider = Mock(side_effect=AssertionError('A saved decision calls no model'))
        other = {**accepted(gh_with_record())['owner_lean_provenance'], 'comment': 99, 'record_sha256': 'f' * 64}
        # The override used the record that is still the newest one. Both checks stay.
        gh, app = fixture()
        _, app, errors, state = run_pipeline(gh, app, provider=provider)
        self.assertEqual((errors, state, app.created), ([], None, []))
        # A later check that is not a success is not in force, whatever it records.
        gh, app = fixture(conclusion='failure', owner_lean_provenance=other)
        _, app, errors, state = run_pipeline(gh, app, provider=provider)
        self.assertEqual((errors, state, app.created), ([], None, []))
        # The override used another record, or records none. Its success does not stay.
        for reason, provenance in (('The newest admin record is another one', other),
                                   ('records no Lean evidence', None)):
            gh, app = fixture(owner_lean_provenance=provenance)
            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, app, provider=provider)
                provider.assert_not_called()
                self.assertEqual(len(app.created), 1)
                self.assertGreater(app.created[0]['id'], 6)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn(reason, state['summary'])

    def merge(self, gh):
        import os
        import tempfile
        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(os.environ, {'GITHUB_SHA': BASE, 'APP_ID': str(APP_ID)}), \
                patch.object(gate, 'OUT', Path(directory)), \
                patch.object(gate, 'request') as provider:
            self.app = Withdrawals()
            try:
                gate.outside_merge_command(gh, gh.pr, 'main', 'live', self.app)
            finally:
                provider.assert_not_called()

    def withdrawn(self, gh, reason):
        """The one write: check 900 fails with the reason first and keeps its decisions."""
        self.assertEqual(len(self.app.writes), 1, self.app.writes)
        ident, data = self.app.writes[0]
        self.assertEqual((ident, data['status'], data['conclusion']), (900, 'completed', 'failure'))
        summary = data['output']['summary']
        self.assertTrue(summary.startswith('Withdrawn at a merge. '), summary[:200])
        self.assertRegex(summary, reason)
        self.assertIn('This check no longer accepts the head', summary)
        self.assertEqual(data['output']['text'], gh.check_runs[-1]['output']['text'])
        self.assertEqual((gh.merge_requests, gh.dispatches), ([], []))

    def merge_fixture(self, **extra):
        gh = OwnerGH()
        gh.comments = [posted(), comment('/protocol-b merge ' + HEAD, 'maintainer')]
        gh.check_runs.append({'id': 900, 'name': gate.CHECK, 'head_sha': HEAD, 'status': 'completed',
                              'conclusion': 'success', 'app': {'id': APP_ID},
                              'output': {'text': json.dumps(accepted(gh, **extra))}})
        return gh

    def test_a_merge_command_reads_the_record_again(self):
        gh = self.merge_fixture()
        self.merge(gh)
        self.assertEqual(gh.merge_requests, [{'sha': HEAD, 'merge_method': 'merge'}])
        self.assertEqual(self.app.writes, [])
        for reason, change in LATER.items():
            gh = self.merge_fixture()
            change(gh)
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(ValueError, 'no longer holds. .*' + reason):
                    self.merge(gh)
                # The successful check does not stay in force for a merge by hand.
                self.withdrawn(gh, 'no longer holds. .*' + reason)
        gh = self.merge_fixture(owner_lean_provenance=None)
        with self.assertRaisesRegex(ValueError, 'records no Lean evidence'):
            self.merge(gh)
        self.withdrawn(gh, 'records no Lean evidence')
        # An incomplete list of changed files is an incomplete reading, so the check does not stay either.
        gh = self.merge_fixture()
        gh.pr['changed_files'] = 2
        with self.assertRaisesRegex(ValueError, 'GitHub omitted changed files'):
            self.merge(gh)
        self.withdrawn(gh, 'GitHub omitted changed files')

    def test_only_a_reading_of_the_record_withdraws_a_check_at_a_merge(self):
        # GitHub could not be read. That decides nothing about the record.
        gh = self.merge_fixture()
        original = gh.pages

        def pages(path):
            if path.endswith('/files'):
                raise gate.RequestError({'status': 502, 'path': path})
            return original(path)

        gh.pages = pages
        with self.assertRaises(gate.RequestError):
            self.merge(gh)
        self.assertEqual((self.app.writes, gh.merge_requests), ([], []))
        # Another refusal of the merge command leaves the check as it was.
        gh = self.merge_fixture()
        with patch.object(gate, 'combined_decision', return_value=(False, 'open')), \
                self.assertRaisesRegex(ValueError, 'Review history has changed or is unresolved; no merge'):
            self.merge(gh)
        self.assertEqual((self.app.writes, gh.merge_requests), ([], []))

    def test_the_last_reading_is_at_merge_readiness(self):
        for reason, change in LATER.items():
            gh = self.merge_fixture()
            original, reads = gh.call, []

            def call(path, method='GET', data=None, gh=gh, change=change, original=original, reads=reads):
                if path == '/pulls/1':
                    reads.append(path)
                    if len(reads) == 1:
                        # The command passed its own reading. This is the read inside merge readiness.
                        change(gh)
                return original(path, method, data)

            gh.call = call
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(RuntimeError, 'no longer holds. .*; no merge'):
                    self.merge(gh)
                self.withdrawn(gh, 'no longer holds. .*' + reason + '.*; no merge')

    def test_a_check_just_published_is_withdrawn_if_the_last_reading_fails(self):
        for reason, change in LATER.items():
            gh = OwnerGH().review_check_passed()
            gh.comments = [posted()]
            original, readings = gate.owner_lean_recheck, []

            def recheck(*args, gh=gh, change=change, original=original, readings=readings, **kwargs):
                readings.append(1)
                if len(readings) == 3:
                    # After the decision and the publication. This is the reading at merge readiness.
                    change(gh)
                return original(*args, **kwargs)

            with self.subTest(reason=reason), patch.object(gate, 'owner_lean_recheck', side_effect=recheck):
                _, app, errors, state = run_pipeline(gh, provider=reading, mode='live')
                self.assertEqual(len(readings), 3)
                self.assertEqual(state['conclusion'], 'success')
                self.assertEqual(len(errors), 1)
                self.assertRegex(errors[0], 'no longer holds. .*' + reason + '.*; no merge')
                self.assertEqual(app.final['conclusion'], 'failure')
                summary = app.final['output']['summary']
                self.assertTrue(summary.startswith('Withdrawn at a merge. '), summary[:200])
                self.assertRegex(summary, 'no longer holds. .*' + reason)
                self.assertIn(state['summary'], summary)
                self.assertEqual(json.loads(app.final['output']['text'])['owner_lean_provenance']['comment'], 31)
                self.assertEqual((gh.merge_requests, gh.dispatches), ([], []))

    def test_an_acceptance_is_never_left_to_a_deferred_merge(self):
        gh = OwnerGH().review_check_passed()
        gh.comments = [posted()]

        def provider(reviewer):
            # A required check is run again after the review began.
            gh.check_runs[0].update(status='in_progress', conclusion=None)
            return reading(reviewer)

        _, app, errors, state = run_pipeline(gh, provider=provider, mode='live')
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(len(errors), 1)
        # A command started this run, and the same command is what to post again.
        self.assertTrue(errors[0].endswith('is not left to deferred auto-merge. Post the same command again when the '
                                           'checks have passed.'), errors[0])
        self.assertEqual(gh.merge_requests, [])
        self.assertIsNone(gh.graphql)
        gh = self.merge_fixture()
        gh.check_runs[0].update(status='in_progress', conclusion=None)
        with self.assertRaisesRegex(RuntimeError, 'is not left to deferred auto-merge'):
            self.merge(gh)
        # The record still holds, so the check stays for the same command posted again.
        self.assertEqual((gh.merge_requests, self.app.writes), ([], []))

    def test_an_accepted_head_merges_at_once(self):
        gh = OwnerGH().review_check_passed()
        gh.comments = [posted()]
        _, app, errors, state = run_pipeline(gh, provider=reading, mode='live')
        self.assertEqual(errors, [])
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(gh.merge_requests, [{'sha': HEAD, 'merge_method': 'merge'}])
        self.assertIsNone(gh.graphql)
        # Five tree reads make one reading of the record: at the start, at the
        # decision, at publication and at merge readiness. The comparison of the
        # list of changed files lists the head and the base once more, at the start.
        self.assertEqual(len(gh.tree_reads), 4 * 5 + 2 * 5)


class Wire:
    """Answers the fixture's data to whole requests, as the real client sends them."""

    def __init__(self, gh):
        self.gh, self.repo, self.headers, self.sent = gh, gh.repo, {}, []

    def call(self, path, method='GET', data=None):
        assert method == 'GET' and data is None, (path, method)
        self.sent.append(path)
        base, _, query = path.partition('?')
        if base.startswith('/contents/'):
            raw = self.gh.blob(base[len('/contents/'):], query[len('ref='):])
            return {'type': 'file', 'size': len(raw), 'encoding': 'base64', 'sha': 'b' * 40,
                    'content': base64.b64encode(raw).decode()}
        if query.startswith('per_page=100&page=') and '/check-runs' not in base:
            page = int(query.rsplit('=', 1)[1])
            return self.gh.pages(base)[(page - 1) * 100:page * 100]
        return self.gh.call(path)

    def api(self, path, method='GET', data=None):
        if path == '/graphql':
            self.sent.append(path)
            return self.gh.api(path, method, data)
        prefix = '/repos/' + self.repo
        assert path.startswith(prefix), path
        return self.call(path[len(prefix):], method, data)


class OutsideRetention(unittest.TestCase):
    """An automatic event on an outside contributor's pull request ends before main runs.

    The completed review it keeps is therefore read against its record in the
    admission step itself. The first tests enter at admit_outside, as the job does.
    """

    @staticmethod
    def reviewed(files=None):
        gh = OwnerGH(files)
        gh.outside = {'author'}
        lane = gate.owner_lean_touched(gh.files)
        gh.comments = [posted()] if lane else []
        gh.check_runs.append({'id': 900, 'name': gate.CHECK, 'head_sha': HEAD, 'status': 'completed',
                              'conclusion': 'success', 'app': {'id': APP_ID},
                              'output': {'text': json.dumps(accepted(gh, lane=lane))}})
        return gh

    def event(self, gh):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            stack.enter_context(patch.dict(os.environ, {**outside_runtime.runtime_env(directory), 'ROUTED_PR': '1'}))
            stack.enter_context(patch.object(gate, 'OUT', Path(directory)))
            stack.enter_context(patch.object(gate, 'start_clients', return_value=(gh, Mock(repo=gh.repo))))
            # The fixture client answers no paged request, so the real reader has its own tests below.
            stack.enter_context(patch.object(gate, 'OutsideReadBudget', side_effect=lambda client, budget: client))
            stack.enter_context(patch.object(gate, 'outside_context', return_value='main'))
            spending = [stack.enter_context(patch.object(gate, name, side_effect=AssertionError(name)))
                        for name in ('outside_reservations', 'outside_reserve', 'outside_model_once', 'request')]
            write = stack.enter_context(patch.object(gate, 'outside_api_once',
                                                     return_value={'id': 200, 'app': {'id': APP_ID}}))
            gate.admit_outside()
            for callback in spending:
                callback.assert_not_called()
            return json.loads((Path(directory) / 'outside-admission.json').read_text()), write.call_args_list

    def test_an_unchanged_record_keeps_the_completed_review(self):
        gh = self.reviewed()
        outcome, writes = self.event(gh)
        self.assertEqual((outcome['stage'], outcome['existing_check'], outcome['full_review']),
                         ('completed_review_retained', 900, False))
        self.assertEqual(writes, [])
        self.assertTrue(gh.tree_reads)

    def test_a_record_that_no_longer_holds_replaces_the_acceptance_with_a_block(self):
        for reason, change in LATER.items():
            gh = self.reviewed()
            change(gh)
            with self.subTest(reason=reason):
                outcome, writes = self.event(gh)
                self.assertEqual((outcome['stage'], outcome['full_review']), ('needs_maintainer', False))
                self.assertIn('The Lean evidence this acceptance used no longer holds', outcome['error'])
                self.assertIn(reason, outcome['error'])
                # A new check of the review's own name is written first, so the old acceptance is not the newest.
                _, path, method, created = writes[0].args
                self.assertEqual((path, method), ('/check-runs', 'POST'))
                self.assertEqual((created['name'], created['head_sha'], created['conclusion']),
                                 (gate.CHECK, HEAD, 'action_required'))
                _, path, method, final = writes[-1].args
                self.assertEqual((path, method), ('/check-runs/200', 'PATCH'))
                self.assertIn('Unattended review not admitted', final['output']['summary'])
                self.assertIn(reason, json.loads(final['output']['text'])['error'])

    def test_a_newer_admin_record_ends_the_acceptance_too(self):
        gh = self.reviewed()
        gh.comments.append(posted(record(note='posted again'), ident=32))
        outcome, writes = self.event(gh)
        self.assertEqual(outcome['stage'], 'needs_maintainer')
        self.assertIn('The newest admin record is another one', outcome['error'])
        self.assertEqual(writes[0].args[3]['conclusion'], 'action_required')

    def test_a_completed_review_must_agree_with_its_pull_request_on_the_lane(self):
        gh = self.reviewed()
        saved = json.loads(gh.check_runs[-1]['output']['text'])
        del saved['owner_lean_provenance']
        gh.check_runs[-1]['output']['text'] = json.dumps(saved)
        outcome, _ = self.event(gh)
        self.assertEqual(outcome['stage'], 'needs_maintainer')
        self.assertIn('records no Lean evidence for a change to the Lean project (src/', outcome['error'])
        # Control: a change outside the root has no record, and none is looked for.
        other = self.reviewed([changed('p.tex')])
        outcome, writes = self.event(other)
        self.assertEqual((outcome['stage'], writes, other.tree_reads), ('completed_review_retained', [], []))

    def test_the_bounded_reader_sends_one_fixed_query_and_only_for_a_record(self):
        lookup = {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': 'IC_1'}}
        client, budget = Mock(repo='x/y', headers={}), [3]
        plain = gate.OutsideReadBudget(client, budget)
        with self.assertRaisesRegex(ValueError, 'cannot write'):
            plain.api('/graphql', 'POST', lookup)
        reader = gate.outside_record_reader(plain)
        self.assertIsInstance(reader, gate.OutsideReadBudget)
        self.assertIs(reader.budget, budget)
        self.assertIs(reader.client, client)
        self.assertEqual(reader.api('/graphql', 'POST', lookup), client.api.return_value)
        client.api.assert_called_once_with('/graphql', 'POST', lookup)
        self.assertEqual(budget, [2])
        refused = {
            'a mutation': {**lookup, 'query': 'mutation($id:ID!){deleteIssueComment(input:{id:$id}){clientMutationId}}'},
            'a longer document': {**lookup, 'query': gate.COMMENT_EDIT_QUERY + ' mutation{x}'},
            'a named operation': {**lookup, 'operationName': 'x'},
            'another variable': {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': 'IC_1', 'body': 'x'}},
            'an identifier that is not text': {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': ['IC_1']}},
            'no variables': {'query': gate.COMMENT_EDIT_QUERY, 'variables': None},
            'no data': None}
        for name, data in refused.items():
            with self.subTest(name), self.assertRaisesRegex(ValueError, 'cannot write'):
                reader.api('/graphql', 'POST', data)
        for path, method in (('/graphql/x', 'POST'), ('/graphql', 'PATCH'), ('/graphql', 'GET'), ('/repos/x/y', 'POST')):
            with self.subTest(path=path, method=method), self.assertRaisesRegex(ValueError, 'cannot write'):
                reader.api(path, method, lookup)
        with self.assertRaisesRegex(ValueError, 'cannot write'):
            reader.call('/issues/1/comments', 'POST', {'body': 'x'})
        self.assertEqual((budget, client.api.call_count, client.call.call_count), ([2], 1, 0))
        budget[0] = 0
        with self.assertRaisesRegex(ValueError, 'budget exhausted'):
            reader.api('/graphql', 'POST', lookup)
        # A client that is not the bounded reader is used as it is.
        other = object()
        self.assertIs(gate.outside_record_reader(other), other)

    def test_the_edit_lookup_is_exactly_the_request_the_reader_lets_through(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        wire = Wire(gh)
        reader = gate.outside_record_reader(gate.OutsideReadBudget(wire, [5]))
        with patch.object(wire, 'api', wraps=wire.api) as sent:
            self.assertTrue(gate.unedited_override_comment(reader, gh.comments[0]))
        (path, method, data), _ = sent.call_args
        self.assertEqual((path, method, sent.call_count), ('/graphql', 'POST', 1))
        self.assertTrue(gate.comment_edit_lookup(data))

    def test_neither_bounded_reader_can_dispatch_a_workflow(self):
        client, budget = Mock(), [5]
        plain = gate.OutsideReadBudget(client, budget)
        for reader in (plain, gate.outside_record_reader(plain)):
            with self.assertRaisesRegex(ValueError, 'Outside bounded reader cannot write'):
                reader.dispatch_workflow('protocol-b.yml', 'main', {'pull_request': '1'})
        self.assertEqual((client.mock_calls, budget), ([], [5]))

    def test_the_real_bounded_reader_reads_a_record_again_within_its_budget(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = accepted(gh)['owner_lean_provenance']
        budget, wire = [240], Wire(gh)
        plain = gate.OutsideReadBudget(wire, budget)
        fresh = gate.owner_lean_recheck(gate.outside_record_reader(plain), gh.pr, saved)
        self.assertEqual(fresh['comment'], 31)
        used = 240 - budget[0]
        self.assertEqual(used, len(wire.sent))
        self.assertIn('/graphql', wire.sent)
        # The whole reading fits several times into what an admission may read.
        self.assertLess(used, 60)
        # Without the one query the record cannot be confirmed, so nothing is kept.
        with self.assertRaisesRegex(ValueError, 'no longer holds. Outside bounded reader cannot write'):
            gate.owner_lean_recheck(plain, gh.pr, saved)
        # An edit is seen through the real reader as well.
        edit_in_place(gh)
        with self.assertRaisesRegex(ValueError, 'no longer holds. Lean evidence refused: the newest admin record was edited'):
            gate.owner_lean_recheck(gate.outside_record_reader(gate.OutsideReadBudget(Wire(gh), [240])), gh.pr, saved)


class Disclosure(unittest.TestCase):
    """Every place that shows a decision made on a record says what the record is."""

    def test_the_round_summary_the_check_and_the_saved_decision_all_say_it(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        _, app, errors, state = run_pipeline(gh, provider=reading)
        self.assertEqual((errors, app.final['conclusion']), ([], 'success'))
        said = gate.owner_lean_disclosure(state['owner_lean_evidence'])
        self.assertIn(said, app.final['output']['summary'])
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertEqual(len(shown), 1)
        self.assertIn('## Review requirement met', shown[0])
        self.assertIn('### Lean evidence\n\n' + said, shown[0])
        stored = json.loads(app.final['output']['text'])['owner_lean_provenance']
        self.assertEqual(stored['limits'], list(gate.OWNER_LEAN_LIMITS))
        self.assertEqual(gate.owner_lean_disclosure(stored), said)

    def test_a_rejected_round_names_the_record_too(self):
        gh = OwnerGH()
        gh.comments = [posted()]

        def provider(reviewer):
            reviewer.history_read = True
            return report(decision='changes_requested', findings=[
                {'id': 'F1', 'location': 'openai-math.rev:1', 'objection': 'The pin moved without a reason.'}])

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(app.final['conclusion'], 'failure')
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertIn('### Lean evidence', shown[0])
        self.assertIn('an owner-attested local build, not a hosted CI run', app.final['output']['summary'])

    def test_what_is_said_claims_no_more_than_the_record(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        said = gate.owner_lean_disclosure(gate.owner_lean_evidence(gh, gh.pr, gh.comments))
        for phrase in ('not a hosted CI run', 'According to the record', 'each registered theorem and the declarations it depends on',
                       'Other declarations in the built modules were only compiled',
                       'Only a registered theorem was compared with a statement written apart from the proof',
                       'does not fix the meaning of any other theorem the project states',
                       'more than the files its build compiles',
                       'The record removes no file of this pull request from the required review scope',
                       "What each reviewer read is in that reviewer's report", 'cannot check that the run happened or was isolated',
                       'accepted as pinned and unreviewed'):
            self.assertIn(phrase, said)
        for phrase in ('Proof modules were kernel-checked', 'not read by the reviewers', 'verified', 'fork ',
                       'exact copies', 'input list'):
            self.assertNotIn(phrase, said)

    def test_other_pull_requests_show_nothing_of_it(self):
        gh = OwnerGH(files=[changed('p.tex')])
        _, app, errors, state = run_pipeline(gh, provider=reading)
        self.assertEqual(errors, [])
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertNotIn('Lean evidence', shown[0])
        self.assertNotIn('Lean evidence', app.final['output']['summary'])


if __name__ == '__main__':
    unittest.main()
