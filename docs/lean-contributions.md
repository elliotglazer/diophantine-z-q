# Contributing to the Lean formalization

The root Lake project contains `ZInQKernel` and the vendored Green–Tao development.
The earlier accepted helper library remains in `lean/`. Both use the committed
Lean 4.35.0 and Mathlib revisions. Do not update these pins incidentally to a proof.

## Current mathematical scope

The root headline proves the original existential statement about an integer
polynomial in 292,890,231,905 variables from five premises:

| Premise | Existing declaration | Exact proof provider recognized by CI |
|---|---|---|
| Six-contact height estimate | `ZInQ.SixContactMin` | `ZInQ.Contrib.sixContactMin` |
| Tian–Yuan–Zhang input | `ZInQ.Literature.TYZThm35ReadingA` | `ZInQ.Contrib.tyzThm35ReadingA` |
| Analytic continuation | `ZInQ.Literature.HeckeContinuation` | `ZInQ.Contrib.heckeContinuation` |
| Functional equation | `ZInQ.Literature.FunctionalEquation5` | `ZInQ.Contrib.functionalEquation5` |
| Gross–Zagier input | `ZInQ.Literature.GrossZagier` | `ZInQ.Contrib.grossZagier` |

This does not formalize the current explicit quartic. A reduction to a published
theorem does not prove that theorem in Lean. The height decomposition is a work
plan; its named propositions are not automatically proved or independent leaves.
The scratch leaf file described in `docs/research/h-decomposition.md` is not in
this checkout. This registry does not claim to expose its contents.

A second result is stated beside the headline and is not part of it. The modules of
`ZInQKernel/Contrib/ManuscriptPole/` prove the same frozen target by the pole route of the
5 November 2026 manuscript (pole curve `y² = x(x - ℓ)(x + 3ℓ)`) from two premises,
`ZInQ.SixContactMin` and `ManuscriptPole.ZInQ.PoleCompleteness` (the manuscript's Theorem 5.2);
the exact type is `ManuscriptPole.expectedHeadline` in `ZInQKernel/Contrib/ManuscriptPole/Statement.lean`.
It proves neither premise, and the kernel contract and its Route K headline are unchanged. The
directory is derived from the Route K modules: change it only with
`python -B scripts/check_manuscript_pole_copy.py --write`, which `Research checks` verifies.

## Submit a focused proof

Put new proof modules under `ZInQKernel/Contrib/`, with imports of the specific
definitions and lemmas they use. CI builds every tracked contribution module,
even if no root file imports it. Ordinary helper lemmas are welcome; they do not
need a registered provider name. Coordinate with the relevant tracker before
duplicating another contributor's proof.

To close a registered premise, provide a closed theorem with the corresponding
provider name and exactly the listed proposition as its type. No additional
explicit, implicit, typeclass or section hypotheses are allowed. A theorem of
type `P → P`, or one requiring `[Fact P]`, does not close `P`. CI checks the full
elaborated type, not the spelling of the theorem or the absence of `sorry` text.
The status table marks a premise proved only when this test and the kernel/axiom
checks pass. Removing it from the headline requires a checked discharge theorem.

Keep statement changes separate and explain why they are needed. The baseline
lock includes definitions used by the target, the existing source tree, compiler
pins and audit code. Changing a lock routes the PR to statement or infrastructure
review. It does not automatically reject a legitimate improvement. The protected
reviewer compares with the trusted base; updating your own manifest cannot give
your change approval.

## Build and audit

From the repository root:

```sh
lake exe cache get
python -B scripts/test_kernel_audit.py
python -B scripts/check_kernel.py
```

`Kernel Lean build and audit` builds both root libraries and every tracked module,
checks the original frozen target, and replays project declarations through Lean's
kernel. It checks the actual dependency bodies for axioms outside `propext`,
`Classical.choice` and `Quot.sound`. The original quarantined frozen file is a
statement reference and is not imported as a proof. Runtime `unsafe` and `partial`
declarations are reported separately, as Lean's replay does not certify their
executable bodies. They cannot supply a recognized proof provider.

CI uploads the exact headline type, premise status, source-contract identity and
timings. When available, it compares against an authenticated successful main-push
report for the base commit. Missing base evidence is shown as **not measured**.
It is never treated as a count of zero proofs or as progress.

Project build reuse uses authenticated artifacts from successful exact-main
pushes or dispatches, covering owned outputs under both `.lake/build` and
`lean/.lake/build`. The pinned Mathlib cache is fetched separately; toolchains
and dependency trees are not archived in the project bundle. Every run still
performs the complete kernel audit. See [verified main build reuse](kernel-verified-reuse.md)
for selection checks, cold fallbacks and deployment-validation limits. New large
dependencies need a measured cold build and warm rebuild before integration.
Prefer the narrow module that supplies a theorem to a project's umbrella import.

## Acceptance

Lean PRs follow the active [Protocol B contributor guide](research-review/README.md):
both approved models review the exact revision. Qualifying Lean-only changes use
the [Lean profile](research-review/protocol-b-setup.md#lean-profile): models check
statements, definitions, hypotheses, axioms, published-leaf assumptions, pins
and contract changes, using the actual kernel audit output. They do not re-prove
theorem proof bodies. Until the kernel audit is isolated, temporary Option A
also requires inspection of every changed Lean hunk, including proofs and
generated or vendored code, for execution and checking-environment effects.
Missing inspection is recorded as incomplete scope. Mixed manuscript, record
or gate changes use full review.
A PR that changes the package under `qualitative/`, or a file under `src/`,
follows the
[owner-attested Lean evidence](research-review/protocol-b-setup.md#owner-attested-lean-evidence)
lane. The configured hosted runners build no Lean project from either folder,
so a repository
admin first posts a record of a local build and an independent kernel check.
Reviewers then check the registered statement, the axioms, the PR's own
statement file and every other changed file in full. Two things are outside
their required reading: the proof bodies of the package's own changed Lean
modules, and new files in `src/ZInQBridge/TauCetiMW/` or
`src/ZInQKernel/Contrib/TauCeti/` that the gate found byte-identical to a
source in the package's input list. Any other file under `src/` has no build
evidence and gets ordinary review.
One paid round is followed by a maintainer decision; another review requires a
write collaborator's `/protocol-b review`. Only a repository admin can override
a finding or incomplete-scope item, with affected claims not outside reviewed.
Editorial notes do not block. There is no mandatory second human or CODEOWNERS
approval. Compilation or queuing alone does not replace the required review.

The repository's default-branch workflow publishes `Protocol B / review` through
the designated App; the former protected controller is retired. The
[dated operator readback](research-review/reviews/activation-2026-11-13/README.md)
records the App binding, computation requirements and up-to-date protection
observed for the public repository, with their verification limits.

Proof-only PRs need not rewrite the manuscript. A PR promoting a new polynomial
record still needs the complete current TeX and matching PDF required by
`docs/release-policy.md`. Licenses and third-party attribution remain as stated
in the repository; this infrastructure change grants no new license.
