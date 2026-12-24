"""Files named README.md outside the build binding, the wording on the pinned library, and no hosted Lean build.

Offline. The first class runs the gate on the fixtures of test_owner_lean_evidence.
The last class reads every workflow file of the repository as text.
"""
import re
import unittest
from unittest.mock import Mock

from test_gate import gate, HEAD, BASE, ROOT, changed, report, run_pipeline, source, workflow
import test_owner_lean_evidence as lean

README = 'src/README.md'


class ReadmeOutsideTheBinding(unittest.TestCase):
    def changed_readme(self, **row):
        """The record was made from the fixture tree. At this head src/README.md has other content."""
        gh = lean.OwnerGH(files=[changed(README, **row)])
        gh.trees = {HEAD: (lean.TREE_HEAD, lean.edited(README, sha='5' * 40))}
        gh.comments = [lean.posted()]
        return gh

    def test_a_changed_readme_needs_no_new_build_and_is_still_reviewed(self):
        gh = self.changed_readme()
        seen = []

        def provider(reviewer):
            seen.append(reviewer)
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(errors, [])
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(len(seen), 2)
        for reviewer in seen:
            # The file is in the diff each reviewer is given, and the record came with it.
            self.assertEqual([item['filename'] for item in reviewer.input['files']], [README])
            self.assertEqual(reviewer.input['lean_owner_evidence']['input_binding'], gate.owner_lean_binding(lean.tree()))
            self.assertIn('A changed README.md is still a changed file under item (4).', reviewer.instructions)
        self.assertEqual(state['owner_lean_evidence']['input_binding']['unbound_names'], ['README.md'])
        self.assertIn('A file named README.md is not bound: according to the record, the folder that was built held none.',
                      app.final['output']['summary'])

    def test_it_stays_in_the_lane_and_waits_for_a_record(self):
        gh = self.changed_readme()
        self.assertTrue(gate.owner_lean_touched(gh.files))
        gh.comments = []
        provider = Mock(side_effect=AssertionError('No review before evidence'))
        _, app, _, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertIn('Lean review awaits owner-attested build evidence for this head.', state['summary'])

    def test_the_list_of_changed_files_must_still_name_it(self):
        gh = self.changed_readme()
        self.assertEqual(gate.owner_lean_changed_files(gh, HEAD, BASE, gh.pages('/pulls/1/files'))['changed'], 1)
        # A list that leaves the changed README out is not the difference of the two commits.
        gh = lean.OwnerGH(files=[changed('docs/x.md')])
        gh.trees[BASE] = (lean.TREE_BASE, lean.edited(README, sha='5' * 40))
        with self.assertRaisesRegex(ValueError, 'the files listed for the Lean project are not the difference '
                                                'between the base and this head'):
            gate.owner_lean_changed_files(gh, HEAD, BASE, gh.pages('/pulls/1/files'))

    def test_added_and_removed_readmes_leave_the_binding_alone(self):
        binding = gate.owner_lean_binding(lean.tree())
        for entries in (lean.without(README), lean.tree() + [lean.blob('comparator/README.md')],
                        lean.tree() + [lean.blob('src/ZInQ/README.md'), lean.blob('scripts/lean/README.md')]):
            gh = lean.OwnerGH()
            gh.trees = {HEAD: (lean.TREE_HEAD, entries)}
            gh.comments = [lean.posted()]
            self.assertEqual(gate.owner_lean_evidence(gh, gh.pr, gh.comments)['input_binding'], binding)
        # Any other file under a bound folder still ends the record.
        gh = lean.OwnerGH()
        gh.trees = {HEAD: (lean.TREE_HEAD, lean.tree() + [lean.blob('src/NOTICE')])}
        gh.comments = [lean.posted()]
        with self.assertRaisesRegex(ValueError, 'build inputs differ from this head'):
            gate.owner_lean_evidence(gh, gh.pr, gh.comments)

    def test_a_record_made_while_readmes_were_bound_is_refused_by_name(self):
        value = lean.record()
        del value['input_binding']['unbound_names']
        gh = lean.OwnerGH()
        gh.comments = [lean.posted(value)]
        provider = Mock(side_effect=AssertionError('No review before evidence'))
        _, app, _, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertIn('the record binds its inputs by another rule about files named README.md; a new build is needed',
                      state['summary'])

    def test_the_statements_say_what_is_bound(self):
        self.assertEqual(gate.OWNER_LEAN_LIMITS[3], 'The files the record binds are more than the files its build compiles. '
                         'A file named README.md is not bound: according to the record, the folder that was built held '
                         'none.')
        instruction = gate.OWNER_LEAN_REVIEW_INSTRUCTION
        self.assertIn('every file under the three folders except files named README.md', ' '.join(instruction.split()))
        guide = (ROOT / 'docs/research-review/protocol-b-setup.md').read_text(encoding='utf-8')
        for text in ('One kind of path under the folders is left out: a regular file whose name is exactly `README.md`, at '
                     'any depth.', 'The record carries that name in the field `unbound_names`.',
                     'Stage no file named `README.md` from the three folders.'):
            self.assertIn(text, ' '.join(guide.split()))


class OnePinnedLibrary(unittest.TestCase):
    def test_the_gate_and_the_guide_speak_of_one_fetched_library(self):
        guide = (ROOT / 'docs/research-review/protocol-b-setup.md').read_text(encoding='utf-8')
        instructions = (ROOT / gate.INSTRUCTIONS).read_text(encoding='utf-8')
        for text in (workflow, guide, instructions):
            self.assertNotIn('pinned fetched libraries', ' '.join(text.split()))
        self.assertIn('The source of the pinned fetched library is outside that scope.', gate.OWNER_LEAN_LIMITS[4])
        self.assertIn('Outside the required scope: the source of the pinned fetched library, and nothing else.',
                      gate.OWNER_LEAN_REVIEW_INSTRUCTION)
        self.assertIn('The source of the pinned fetched library is outside the required scope', ' '.join(guide.split()))

    def test_a_withdrawal_speaks_of_its_own_head(self):
        # A later head can be accepted by a carry-over, without a new review command.
        self.assertIn("A new acceptance of this head needs a valid record and a new review command.", source)


class NoWorkflowCompilesLean(unittest.TestCase):
    """The guide says that no hosted job builds the Lean project.

    Every workflow file is read as text, line by line. A build tool named as a
    command is found, and so is an action whose name mentions Lean. A script that
    a workflow runs is not followed, so the project's two scripts that build are
    named here and may only be checked for syntax.
    """
    FILES = sorted((ROOT / '.github/workflows').glob('*.y*ml'))
    TOOL = re.compile(r"(?:^|[^A-Za-z0-9_./'\"-])(?:lake|elan|leanc|lean4export|lean4checker|leanchecker)(?=\s|$)")
    LEAN = re.compile(r"(?:^|[^A-Za-z0-9_./'\"-])lean\s+(?:-|\S+\.lean\b)")
    BUILDERS = ('scripts/lean/verify.sh', 'scripts/lean/setup.sh')
    SYNTAX_ONLY = re.compile(r'(?:test -x|bash -n|sh -n) (?:scripts/lean/verify\.sh|scripts/lean/setup\.sh)')

    def lines(self):
        for path in self.FILES:
            for number, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
                if not line.strip().startswith('#'):
                    yield f'{path.name}:{number}', line

    def builds(self, line):
        return bool(self.TOOL.search(line) or self.LEAN.search(line))

    def test_every_workflow_file_is_read(self):
        names = {path.name for path in self.FILES}
        self.assertLessEqual({'protocol-b.yml', 'headline.yml', 'research-checks.yml'}, names)
        self.assertEqual(len(names), len(list((ROOT / '.github/workflows').iterdir())))

    def test_the_detector_finds_a_build(self):
        for line in ('lake build', '        run: lake exe cache get', 'elan toolchain install v4.34.1',
                     'lean --version', '  lean src/ZInQ/A.lean', 'curl x | sh && elan default stable',
                     'cd src && lake build ZInQ', 'lean4export Mod > out', '        run: |\n          lake'):
            self.assertTrue(self.builds(line), line)
        for line in ("      - 'lakefile.toml'", "      - 'lean-toolchain'", "name in {'light', 'lean'}",
                     'python3 -B scripts/lean/check_source.py --recorded', 'the Lean project', "'lean4export': 'a'",
                     'wait-lean', '.lake/packages', 'lake-manifest.json'):
            self.assertFalse(self.builds(line), line)

    def test_no_workflow_names_a_lean_build_tool_as_a_command(self):
        found = [(where, line.strip()) for where, line in self.lines() if self.builds(line)]
        self.assertEqual(found, [])

    def test_no_action_installs_lean(self):
        used = [(where, line.split('uses:', 1)[1].strip()) for where, line in self.lines() if 'uses:' in line]
        self.assertTrue(used)
        self.assertEqual([item for item in used if re.search('lean|elan|lake', item[1], re.I)], [])

    def test_the_scripts_that_build_are_only_checked_for_syntax(self):
        named = [(where, line.strip()) for where, line in self.lines() if any(name in line for name in self.BUILDERS)]
        outside = [item for item in named if not item[0].startswith('protocol-b.yml:')]
        self.assertTrue(outside)
        for where, line in outside:
            for part in line.split('&&'):
                self.assertTrue(self.SYNTAX_ONLY.fullmatch(part.strip()), (where, line))
        # The gate names these scripts in its messages. Its jobs run one thing, the embedded program.
        runs = [line.split('run:', 1)[1].strip() for where, line in self.lines()
                if where.startswith('protocol-b.yml:') and re.match(r'\s+run:', line)]
        self.assertTrue(runs)
        for command in runs:
            self.assertTrue(command == '|' or command.startswith('python3 "$RUNNER_TEMP/protocol-b.py" '), command)

    def test_the_gate_program_starts_the_pdf_tools_and_nothing_else(self):
        self.assertEqual(source.count('subprocess.run('), 1)
        self.assertIn('subprocess.run(pdf_command(source, output, start, count),', source)
        for other in ('os.system', 'os.popen', 'os.exec', 'os.spawn', 'Popen', 'check_output', 'check_call', 'pty.'):
            self.assertNotIn(other, source)


if __name__ == '__main__':
    unittest.main()
