# Actual pure right-equivalence descent and variable labels (1345)

Two promoted modules passed strict Lean 4.24.0 and standard-only axiom checks. The proof works with the closed subgroup fixing 1 and the actual finite jet transporter; it descends actual right equivalences between original scalar-extended power series, not contact equivalences with a unit. The variable-label adapter uses the original actual reindexing. This is conditional on precisely the Chevalley and Nullstellensatz inputs and the given scalar-extended right equivalence; the marked common coefficient source must still be supplied. The selected run was partial: aggregate exit 1, three failed probes and one dependent row skipped. No Remark 3.3 or full source-build closure is claimed.

## Strict receipt


### Sec033ActualPureRightJetDescent

```text
'HigherReconstruction.ContactDescent.Frame.right_closed33' depends on axioms: [propext, Classical.choice, Quot.sound]
'HigherReconstruction.ContactDescent.Frame.rational_right33' depends on axioms: [propext, Classical.choice, Quot.sound]
'HigherReconstruction.ContactDescent.Frame.projected_right_piece33' depends on axioms: [propext,
'HigherReconstruction.ContactDescent.right_from_levels33' depends on axioms: [propext, Classical.choice, Quot.sound]
'HigherReconstruction.ContactDescent.Disk.right_simultaneous33' depends on axioms: [propext,
'HigherReconstruction.ContactDescent.Disk.right_descent33' depends on axioms: [propext, Classical.choice, Quot.sound]
elapsed=8.20 peak_rss_kb=2225928 exit=0
STRICT_STANDARD_ONLY 6
```

### Sec033ActualPureRightJetDescentLabels

```text
'HigherReconstruction.ContactDescent.Disk.right_descent_labels33' depends on axioms: [propext,
elapsed=1.22 peak_rss_kb=2572756 exit=0
STRICT_STANDARD_ONLY 1
```

## Source/object SHA-256

```text
d9a8422bae62e41ec0f0ef865355ff742791e16a73e6ff061c64166baf2841e8  HigherReconstruction/PaperJoins/Sec033ActualPureRightJetDescent.lean
6e6956ac101e36030ff81be623a9c6ccf03390df8160205529bcd98979f3a4df  build/objects/HigherReconstruction/PaperJoins/Sec033ActualPureRightJetDescent.olean
4645e8f4c55c8b963c91e04e4b1e0b77291a0a8c134923f0417321015ac28aad  HigherReconstruction/PaperJoins/Sec033ActualPureRightJetDescentLabels.lean
9fee8cc4c3c068860567378aaf75e7b3d570552618b6b10e0cd333cf9c227047  build/objects/HigherReconstruction/PaperJoins/Sec033ActualPureRightJetDescentLabels.olean
```
