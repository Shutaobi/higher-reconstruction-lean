# Higher Reconstruction — Lean formalization

Companion Lean 4 development for **Reconstruction of hypersurface singularities from dg categories and contraction algebras**
Preprint: [Hexagon Maths 2612.05975v1](https://hexagonmath.org/2612.05975v1).

> **Status (27 December 2026): Stage 1 relative formalization accepted.** The selected source-only replay, cold signature emission, independent paired endpoint verification and final scope adjudication passed. This verifies the paper’s internal proof chains relative to stated literature/model inputs. It is not an unconditional formalization or a turnkey, independently reproduced public release. See [Stage 1 verification](docs/STAGE1-VERIFICATION.md).

The development formalizes the paper's internal proof chains relative to explicitly specified external literature theorems and standard mathematical model realizations. In particular, it studies hypersurface reconstruction up to contact equivalence and Knörrer stabilization, nonfree MCM and contraction-algebra reconstruction, finite Postnikov data, and the marked D₅ examples.

## What has been checked

The historical strict continuation ledger comprises **245 modules and 557 queried declarations**. These are audited continuation counts, not the total number of declarations in this repository. Each accepted query has only the standard Lean foundations `propext`, `Classical.choice`, and `Quot.sound`. No new custom axiom or `sorryAx` occurs in those checked declarations' transitive axiom lists.

The final Stage 1 audit verified **8,816 selected project source modules**, **1,501 declaration-origin queries**, and **51 paired exact-signature segments** covering **80 current roles (68 theorem declarations and 12 proof-data definitions) plus two historical regression roles**. All 40 original numbered rows have reviewed relative semantic coverage; the selected endpoint dependencies use only Lean’s standard axioms. Four signatures required narrowly scoped comparison of 14 hygienic lambda display-name insertions, preserving all other expression data. The [verification report](docs/STAGE1-VERIFICATION.md) gives the scope and the exact frozen source revision.

See the [complete 40-row paper index](docs/PAPER_INDEX.md) for exact Lean declaration names and pinned source links. Selected original-result endpoints:

| Paper | Checked source / result |
| --- | --- |
| Proposition 4.2 | [Arbitrary-dimensional nonfree MCM reconstruction from genuine vertex models](proof-audit/current/HigherReconstruction/PaperJoins/Sec042OriginalArbitraryNonfreeMCMFromGenuineVertexReadModels.lean) |
| Corollary 5.4 | [Isolated fixed-lift reconstruction with the specified ordinary algebra isomorphism](proof-audit/current/HigherReconstruction/PaperJoins/Sec054OriginalFixedLiftAndRingsFromNamedInitialKeller.lean) |
| Corollary 7.8 | [Reconstruction from the same geometric sides and named HK/VdB inputs](proof-audit/current/HigherReconstruction/PaperJoins/Sec078OriginalSameGeometricSidesNamedHKVdBActualInitialKeller.lean) |
| Theorem 8.1 | [Original theorem from the computed normalized marked common source](proof-audit/current/HigherReconstruction/PaperJoins/Sec081OriginalTrueTheoremFromComputedSameUKarAndMOVGD.lean) |
| Corollary 8.5 | [Original corollary, including arbitrary ordinary markings and the higher-data obstruction](proof-audit/current/HigherReconstruction/PaperJoins/Sec085OriginalTrueCorollaryFromComputedSameUKarAndMOVGD.lean) |

See [the latest strict audit](proof-audit/current/AUDIT-StrictContinuations-1428.md) and the [earlier arbitrary MCM](proof-audit/current/AUDIT-StrictContinuations-1420.md) and [fixed-lift/same-geometry](proof-audit/current/AUDIT-StrictContinuations-1418.md) audit notes. The current proof-source checkpoint is [`7008287a`](https://github.com/Shutaobi/higher-reconstruction-lean/commit/7008287a9f51c17d025663e7744f1b64505f0668).

## Trust boundary

- **Relative formalization:** named literature results and standard model-realization inputs are explicit hypotheses or structure fields in theorem types. They are not silently introduced as Lean axioms.
- **Internal reasoning:** original comparisons, computations, and proof steps are constructed in Lean wherever claimed verified. An axiom report alone does not establish that a mathematical hypothesis has the intended meaning or that it has been discharged.
- **External inputs:** the [external-input register](docs/EXTERNAL_INPUTS.md) records the candidate literature interfaces and distinguishes them from original obligations. The final [reviewed input list and binding map](docs/stage1-external-inputs.json) distinguishes 51 named literature/model records and 141 exact reviewed bindings from custom Lean axioms. These inputs remain assumptions in the relative verification.
- **Research status:** the [independent audit](docs/independent-audit-2026-12-22.md) and [source checkpoint note](LEAN_GIT_SNAPSHOT.md) document earlier checkpoints and limitations. Historical files are preserved; their presence is not a claim of acceptance.

## Repository and toolchain

- Lean: [4.24.0](lean-toolchain).
- Mathlib: pinned revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; dependency versions are recorded in [`lake-manifest.json`](lake-manifest.json).
- [`HigherReconstruction/`](HigherReconstruction/) contains the root library; [`proof-audit/current/`](proof-audit/current/) contains checked proof joins and associated audit notes.
- Historical source layers are retained to permit provenance and source-closure checks. Build products, private logs, credential files, and local object banks are not part of the published source checkpoint.

To inspect the pinned proof checkpoint with the declared toolchain:

```sh
git clone https://github.com/Shutaobi/higher-reconstruction-lean.git
cd higher-reconstruction-lean
git checkout 7008287a9f51c17d025663e7744f1b64505f0668
lean --version
```

The existing [Lake configuration](lakefile.toml) defines the root library target. **A successful ordinary `lake build` is not a whole-paper audit:** it does not necessarily include every historical or separately staged proof join. The accepted source selection is now published as [a module-to-Git-source manifest](docs/selected-project-sources.tsv) and a [source verifier/exporter](tools/check_selected_sources.py). Run it on the default branch (it checks the frozen proof commit directly); it verifies every selected source blob and can lay out canonical module paths. The complete portable, independent from-clone compilation workflow is still to be packaged and tested. Do not interpret the source verifier as a Lean build.

## Provenance

The companion development was produced with substantial AI assistance and iterative Lean checks. It is intended to make the internal proof dependencies and remaining mathematical inputs inspectable, rather than to substitute a successful build for mathematical review. The preprint states its own AI-assistance and authorship disclosures; cite the preprint together with the pinned source revision when discussing this formalization.
