# Stage 1: relative formalization verification

**Accepted 27 December 2026.** Companion to [Reconstruction of hypersurface singularities from dg categories and contraction algebras](https://hexagonmath.org/2612.05975v1). Frozen proof source: [7008287a9f51c17d025663e7744f1b64505f0668](https://github.com/Shutaobi/higher-reconstruction-lean/commit/7008287a9f51c17d025663e7744f1b64505f0668).

## What passed

| Check | Result |
| --- | --- |
| Selected project source-only replay | 8,816 project modules; 8,084 verified carried objects and 732 freshly built modules in the final corrected selection |
| Normal declaration-origin observation | 1,501 queries |
| Cold signatures | 51 segments; native process exit 0 |
| Independent paired signature verification | 51 segments: 41 actual successful checks retained from the preceding attempt, 10 newly checked; all genuine exit 0 |
| Original-numbered-row semantic scope | 40 reviewed rows (35 theorem, 3 theorem plus proof data, 2 proof data) |
| Exact signature endpoints | 80 current roles (68 theorem declarations, 12 proof-data definitions), plus 2 historical regression theorem roles |
| Original internal obligations in reviewed scope | 0 open internal ports |
| Named literature/model inputs | 51 grouped records, 141 reviewed binder/field bindings |
| Custom or unauthorized axioms in checked endpoint dependencies | 0; standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound` |

The final native owner, child witness and separate root observation returned exit 0; an independent final scope/material check also passed. The private audit retains the full provenance evidence, historical failed attempts, physical object identities, and actual process receipts. Compact integrity commitments are:

- Frozen source selection manifest SHA-256: `4a195587e2a8528b21a09d62912feb55a3369f4a647ed6d2b1a3d95fd6aa301a`.
- Final paired verification report SHA-256: `4a078fe4a405daae4a91b83b5d66cf89f63677cec7c1ec355ec030272e1c58ed`.
- Root native observation SHA-256: `aa7010d4521d4111cd46a67a15d961260eb8b579063a40c9f99577b637cb946b`.
- Final relative acceptance record SHA-256: `527767a21cc1db7aa9cfe1073675d8007bad3f80f6ee7c2882bc43e382521d4d`.

These are commitments to the actual detailed internal audit, not a public download of the raw evidence or proof by hash alone.

Four original-result signatures (Theorem 5.3, Proposition 4.2, Theorem 8.1, Corollary 8.5) differed in 14 hygienic lambda-bound display-name fields. Each exception was pinned to the exact paired evidence and verified by complete expression comparisons: all other data, including bound-variable references, constants, universe levels, binder domains, conclusions and axiom sets, stayed unchanged. No blanket alpha-normalization or weak matching of statement types was used.

The comparison is between historical selected-object PRE evidence and actual corrected selected-source COLD evidence. It is not represented as a coherent PRE replay of the corrected selection.

## Mathematical trust boundary

This is **relative** verification of the original internal reasoning, not a proof from foundations of all cited literature theorems or model-realization assumptions and not a guarantee against errors in modeling those hypotheses. The [reviewed external input and binding register](stage1-external-inputs.json) identifies the 51 records and 141 exact bindings. These are explicit inputs to the verified declarations, not additional Lean axioms. The two historical regression roles are not counted as current paper endpoints. Proof-data definitions are not called theorems. The original paper's AI-assistance disclosure remains applicable.

## Reading and reusing the sources

The [paper result index](PAPER_INDEX.md) supplies exact declaration names and pinned source links for all 40 original numbered rows. The public repository contains the frozen proof sources and pinned Lean 4.24.0 and Lake/Mathlib dependency metadata. Historical layers are retained for provenance. The [selected project source map](selected-project-sources.tsv) lists the 8,816 exact canonical module names, committed source paths, SHA-256 hashes and direct import lists. It excludes compiled objects, caches, private absolute paths and logs.

From the current default branch:

```sh
git clone https://github.com/Shutaobi/higher-reconstruction-lean.git
cd higher-reconstruction-lean
python3 tools/check_selected_sources.py
# Optional: create a new, canonical source-only tree.
python3 tools/check_selected_sources.py --materialize ./selected-lean-sources
```

The verification script reads the frozen Git blobs directly; it does not require or alter the checked-out proof sources. The read-only source check was run against all 8,816 project blobs successfully. The optional exporter lays out those sources by module name; it neither downloads dependencies nor invokes Lean. For dependency versions use `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` from the frozen proof revision.

**Limitations:** the source map and read-only verifier support review and reuse; a fresh-clone, all-module portable build on an independent computer has not yet been demonstrated. A generic `lake build` of the historical root target is not the complete paper replay. The private accepted replay used an explicitly selected dependency graph, per-module resource settings and an independent native verification procedure. No local object bank, large raw signature evidence or credentials are included. Do not assume that public visibility grants a software reuse license; the repository has no verified repository-level license at this checkpoint.
