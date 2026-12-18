# Third-party sources and dependencies

## Version 22 construction inputs

Jose Brox's 175-variable data are copied unchanged from the contribution note accepted in PR175 at `dda0439aa44a63a05d4ef7c58230caed6df8e628`, itself pinned to `JoseBrox/diophantine-z-q_improvements@6864691d536057574be873667936610da6a4ea99`. The contribution's source and licence notices remain authoritative. The [selected input hashes](research/version22/construction/INPUTS.json) and the [unchanged Fable lineage report](research/version22/reviews/fable-pr175-lineage.md) preserve provenance. No third-party program is executed by the new independent checker. The external mathematical input is cited by its exact arXiv v2 edition; no paper scan is redistributed.

Project licensing applies only to original project material. It does not relicense the upstream software, papers, source excerpts, or theory files referenced or preserved by this project. Keep any notices supplied with those materials.

## Mathematical sources

- Sohail Farhangi with ChatGPT 6, [*A conditional Diophantine definition of Z in Q from four arithmetic inputs*](October%2011%20Manuscript/ZIsDiophantineInQBySohailsGPT-6.pdf), October 11, 2026. The manuscript is preserved without modification alongside its [provenance and comparison notes](October%2011%20Manuscript/README.md). Its provenance is separate from the current Version 6 collaboration credit.
- OpenAI, [*Hilbert's tenth problem over the rational numbers*](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf), October 6, 2026. This is a mathematical input cited by the manuscripts in this repository, not a proof produced by this repository.
- Jonas Bayer, Marco David, Benedikt Stock, Abhik Pal, Yuri Matiyasevich, and Dierk Schleicher, [*Diophantine Equations and the DPRM Theorem*](https://isa-afp.org/entries/DPRM_Theorem.html), Archive of Formal Proofs, June 6, 2022. The entry is distributed under the BSD license linked on its page. The alpha-sequence and exponentiation constructions are credited in the relevant project sources. The curated construction directory does not vendor the Isabelle development.
- Other mathematical sources for [Version 3](manuscripts/archive/quartic_9625.pdf) are identified in its bibliography and [dependency evidence](docs/quartic-9625/README.md). The October 11 manuscript has its own bibliography. Historical review reports preserve their particular citations and scope.

## Version 21 construction sources

José Brox supplied the explicit 229-variable construction accepted in PR158.
It builds on Gemini 4 Carbon's three-detector construction and Brox's
additive-detector framework. The source package also attributes its additional
independent exact-integer computations and preparation to GPT-6.
The [selected input inventory](research/version21/construction/INPUTS.json)
pins nine original data files. The [construction notice](research/version21/construction/NOTICE.md)
identifies their parent and inherited notices, and distinguishes them from
the independently written manuscript and finite checkers. No earlier released
source is changed.

## Version 20 construction sources

Gemini 4 Carbon supplied the explicit247 data and normalization certificate,
building on José Brox's construction. The [selected input inventory](research/version20/construction/INPUTS.json)
preserves their original bytes. The unbalanced 244-coordinate input is identical
to the retained Version 19 input; its upstream provenance and notices remain
in that release. See the [Version 20 construction notice](research/version20/construction/NOTICE.md)
for the distinction between supplied data and independently written checkers.

## Version 19 construction sources

The selected Brox sources are preserved at commit
`cd474ee67104586c9d71885a7c95e8a21f12ca0c` of
[diophantine-z-q_improvements](https://github.com/JoseBrox/diophantine-z-q_improvements).
Their [input inventory](research/version19/construction/INPUTS.json) records the
original bytes. The [pinned upstream license](research/version19/construction/inputs/jose/LICENSE)
is Creative Commons Attribution 4.0 International. The explicit 250-coordinate
data were supplied by Gemini 4 Carbon, building on Brox's construction. See the
[construction notices](research/version19/construction/NOTICE.md) for attribution
and the distinction between upstream data and the independent checkers.

## Version 18 construction sources

The 196-coordinate reduction is Jose Brox's construction at commit `5c35db3253a70b0875acec4b451cdaac4da3c8fd` of [diophantine-z-q_improvements](https://github.com/JoseBrox/diophantine-z-q_improvements). The [source pins](research/version18/196/provenance/SOURCE-PINS.json) authenticate all 29 preserved source files. The selected table is the unbalanced `family196/polynomial.json`; other supplied variants are retained provenance, not additional selected records.

The parent is Gabriel Conant's supplied `H10-quartic198.zip`, SHA-256 `33439f62ec243375b19f50c2801cad36500f21902285a82e5c08984a0c5568c4`. Its [complete package](research/version18/198/upstream/H10-quartic198/) retains its original layout, credits and notices, including Brox's parent sources at `e950bd2`. The [package inventory](research/version18/198/provenance/PACKAGE-PINS.json) identifies the exact bytes. Preserve the supplied `source/LICENSE` and `source/THIRD_PARTY.md`; the project's license does not relicense them. The new independent checkers and proof components identify their own authorship and scope.

## Version 9 contribution

Gabriel Conant with ChatGPT supplied the November 7, 2026 odd-product reduction and the November 6 point-chart note. The contributed files in `quartics/quartic-523-540/` preserve their credits. `INTEGRATION.json` identifies the exact source archive and the two verifier repairs. The current manuscript incorporates these arguments and explicitly connects their inherited inputs to its earlier proofs. The original project license does not relicense contributed or cited third-party material.

## Version 6 sources

The project credits the collective agentic notes of Stefan Baranczuk, Jose Brox, Gabe Conant, Sohail Farhangi, James Freitag, Elliot Glazer, and Caroline Terry. The 962-variable construction continues the independent reconstruction described below, with its own source changes and checks. The degree-four obstruction also follows the public improvements notes. The [Version 6 inventory](docs/quartic-962/README.md) binds each application to its exact source and review scope.

Version 6 proves the required fixed Gaussian ray-field special case within the manuscript rather than assuming Frei–Tinková's theorem. Their work remains credited for the method. The replacement uses published results whose exact inspected versions are recorded in the inventory; no blanket claim is made that all final publisher texts were accessible. Downloaded reference articles and page images used for this new research are identified by source metadata and hashes rather than included in the new research directory.

## Version 5 sources, preserved

The Version 5 quartic reconstructs formulas from José Brox's [public improvements manuscript](https://github.com/JoseBrox/diophantine-z-q_improvements), pinned by commit and hash in the [package provenance](quartics/quartic-1272/PROVENANCE.json). Brox receives credit for the shared-point construction, detector formulas, fixed scales and affine anchor change. The reconstruction, gate program and independent checking are identified separately. This is not a redistribution of an unavailable original coefficient archive.

Zhi-Wei Sun's [arXiv:2610.20691](https://arxiv.org/abs/2610.20691) supplies the simultaneous prime-pattern argument. The manuscript includes its application and the audited derivation, with individual published and preprint inputs recorded in the [Version 5 inventory](docs/quartic-1272/README.md). In particular, publication status for Frei–Tinková is not inferred from its arXiv upload. Preserved source material retains its own authorship and terms; repository licensing applies only to original project material.

## November 6 supplied research

The mathematical articles and ledgers under `research/2026-11-06-collaborator-notes/supplied/` were supplied for this collaborative project. They remain unchanged and retain their printed credits and terms. The two standalone PDFs were described as notes from Sohail Farhangi's collaborator; no more specific authorship is inferred. `SUPPLIED_SOURCES.json` records every source and hash. The repository license does not relicense these documents. The comparison and height-replacement note distinguish their claims from the current manuscript's accepted inputs.

## Build and proof dependencies

| Dependency | License/source of terms | How it is used |
| --- | --- | --- |
| Lean 4 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.35.0/LICENSE) | Compiler and proof kernel; installed separately |
| Mathlib 4 and its dependencies | [Mathlib license](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/LICENSE), plus each dependency's notices | Imported by Lean; exact repositories and revisions are in `lean/lake-manifest.json` |
| Tectonic | [Upstream licenses](https://github.com/tectonic-typesetting/tectonic/tree/tectonic%400.17.0) | Downloaded, hash-checked paper compiler; not committed here |
| TeX packages and fonts | Notices in the pinned Tectonic/TeX bundle and the respective package sources | Downloaded build inputs; not committed here |
| GitHub Actions | Each pinned action's upstream license | CI orchestration; referenced by commit hash |

The curated Lean files retain their original comments and attributions. A clean checkout fetches dependencies from their declared upstream repositories; it does not substitute a private dependency tree.

## Historical research archive

The research handoff is a provenance archive with a broader scope than the curated source tree. It includes third-party PDF references, Isabelle theory files, and source excerpts. Those files retain their own authorship and terms.

[Archive reference inventory](docs/archive-reference-inventory.json) groups the saved PDF references and Isabelle theory files by content hash and records their original paths. It is not a complete license audit of every excerpt in the archive. The corresponding historical manuscript's bibliography, archive source manifests, and original documents should be used to resolve attribution and redistribution terms.

The archive inventory does not establish permission to redistribute every source. Where redistribution is not permitted or remains unresolved, use a reference and source URL instead of a copy. The project's original-work license does not relicense the archive's third-party material.

## Integer-to-rational polynomial compiler

`ZInQKernel/Contrib/H10Reduction.lean` uses the compiler from The Omega Institute's
trureturing at commit `1441f3643dbae388fc0b90e134bb5677637045d0` through loning's
port preserved in the Deicyde fork. The file header records the original source
and adaptation. [Source](https://github.com/the-omega-institute/trureturing/blob/1441f3643dbae388fc0b90e134bb5677637045d0/D5/S0/Computability/Diophantine/IntegerToRational.lean) · [Archived port](https://github.com/Deicyde/diophantine-z-q/blob/717d8e1c90b1f9a271c865de6e094de68a0a1ed4/contrib-upstream/pr150/ZInQKernel/Contrib/H10Reduction.lean) · [Apache 2.0 license](ThirdParty/H10Reduction.LICENSE)
