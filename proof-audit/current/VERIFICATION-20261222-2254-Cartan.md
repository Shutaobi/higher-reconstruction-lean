# Verification, 2026-12-22 (original Cartan column)

- Extended Sec081FixedCechColumn.lean additively, preserving both earlier statements. Source SHA-256 85adb0e691aad1d3d24ba7b3b70f69c31c348cc3370c754322497f3aa51ca518; object SHA-256 c7db1636104a97c8bb43cb05373f25fbd9d163286474bf4090c2be868c128d3f.
- Lean 4.24.0, pinned baseline donor, lean -j1 -DwarningAsError=true -o, actual exit 0 in 42.19 seconds. All three explicitly queried declarations have only standard Lean axioms.
- Original Cartan augmented bounded flat complex now supplies the relevant reduced fixed column injection and exactness on the same maps, via Cech.retyped; supplying the geometric model and all marked family identifications is still required. Not Theorem 8.1 acceptance.
