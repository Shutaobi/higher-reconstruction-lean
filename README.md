# Higher Reconstruction

Lean 4 formalization accompanying [*Reconstruction of hypersurface singularities from dg categories and contraction algebras*](https://hexagonmath.org/2612.05975v1).

The development covers reconstruction of complete local hypersurface singularities from dg categories, reconstruction from contraction algebras and nonfree maximal Cohen–Macaulay modules, finite Postnikov data, and the marked D₅ examples. The proofs are formalized relative to explicit literature results and model-realization inputs.

## Requirements

- Lean 4.24.0
- Mathlib and other dependencies pinned in [`lake-manifest.json`](lake-manifest.json)
- Python 3 and Git for the source-selection utilities

## Getting started

```sh
git clone https://github.com/Shutaobi/higher-reconstruction-lean.git
cd higher-reconstruction-lean
python3 tools/check_selected_sources.py
```

The source checker verifies the selected project files against the committed source revision. To export them with canonical Lean module paths:

```sh
python3 tools/check_selected_sources.py --materialize ./selected-lean-sources
```

The frozen proof source is [`7008287a`](https://github.com/Shutaobi/higher-reconstruction-lean/commit/7008287a9f51c17d025663e7744f1b64505f0668). The repository retains historical source layers; the source exporter does not install dependencies or compile Lean. The existing Lake configuration defines the root library target, but an ordinary `lake build` does not replay every separately staged proof module.

## Documentation

- [Paper result index](docs/PAPER_INDEX.md) — exact Lean declaration names and source links for the numbered results.
- [External inputs](docs/stage1-external-inputs.json) — named literature and model-realization inputs, with corresponding theorem bindings.
- [Selected project sources](docs/selected-project-sources.tsv) — canonical module names, committed source paths, hashes and imports.
- [Verification report](docs/STAGE1-VERIFICATION.md) — verification scope, methodology and reproducibility details.

## Citation

Please cite the [preprint](https://hexagonmath.org/2612.05975v1) together with the pinned Lean source revision when referring to the formalization. The development was produced with substantial AI assistance.
