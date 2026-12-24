# Actual relative native windows and signed tensor range (1336)

Two promoted modules passed the PC Lean 4.24.0 kernel checks (warning-as-error and standard-only axiom audit). The selected relative candidate run was partial: aggregate exit 1, six probe failures and dependent rows skipped. This is not theorem-level closure or clean-source acceptance. Corrected candidates are being tested in 1337.

## Strict receipt


### Sec033ActualNativeRelativeSourceTargetWindows

```text
'HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.actualRelativeSourceWindows33' depends on axioms: [propext,
'HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.actualRelativeTargetWindows33' depends on axioms: [propext,
'HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.relativeNativeSourceMC33' depends on axioms: [propext,
'HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.relativeNativeTargetMC33' depends on axioms: [propext,
elapsed=4.86 peak_rss_kb=2843272 exit=0
STRICT_STANDARD_ONLY 4
```

### Sec033ActualRelativeTensorSignedRange

```text
'HigherReconstruction.HRForms.signed_relativeRange33' depends on axioms: [propext, Classical.choice, Quot.sound]
'HigherReconstruction.HRForms.relativeTensorSubtype_injective33' depends on axioms: [propext,
'HigherReconstruction.HRForms.relativeTensorRange_of_formSubtype33' depends on axioms: [propext,
elapsed=2.79 peak_rss_kb=2647908 exit=0
STRICT_STANDARD_ONLY 3
```

## SHA-256 source/object receipts

```text
5358a2a5adf3a13ed146ab6e0e48cbf87a233c4e16bdec0cddfb942cf15c946b  HigherReconstruction/PaperJoins/Sec033ActualNativeRelativeSourceTargetWindows.lean
0fd3948e43fd33e65a39c4198dbd6afaaa3dc03e8e6ac6f53a1c57620a8a1f0c  build/objects/HigherReconstruction/PaperJoins/Sec033ActualNativeRelativeSourceTargetWindows.olean
96467acbb2ab5f361c1b95e811613bfd855a3eada55cdda750bd621eea0cf7bf  HigherReconstruction/PaperJoins/Sec033ActualRelativeTensorSignedRange.lean
a55fd9d73fe2883934e0c4c9420d3c27b31e39f5317ecab6200876f318ab4005  build/objects/HigherReconstruction/PaperJoins/Sec033ActualRelativeTensorSignedRange.olean
```
