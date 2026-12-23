# Strict verification: batch 1173 (formal archives)

Three individual formal source modules passed Lean 4.24.0 with warningAsError and standard kernel axioms only.

- Actual full-dual ordinary Hochschild transport at every class representative, including inverse localization evaluated on each word.
- Chosen original MCM frame, including the zero module case.
- Literal specialization of the single total affine equation followed by completion; not yet a common simultaneous resolution or tilting family.

This is a relative intermediate certificate, not Phase 1 completion. Other successful probes are undergoing archival compilation. Actual original H0 comparison, full reconstruction and complete geometric ingress remain outstanding.

## Exact local compile receipts

### Sec053ActualEveryFullDualHHClassRepresentative

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalCechThetaRepresentative53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=25.81 peak_rss_kb=3471752 exit=0
e72d0c2029d6d2bb2e37871cd94cdab24a986ecb3d3d159b058c8bbf463485ad  HigherReconstruction/PaperJoins/Sec053ActualEveryFullDualHHClassRepresentative.lean
38f9468c574fa5d51d41ef89e0de924a088f3dc9280a5fa761a6c0933d1ab1a5  build/objects/HigherReconstruction/PaperJoins/Sec053ActualEveryFullDualHHClassRepresentative.olean
```

### Sec051OriginalChosenMCMFrameWithZero

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.originalChosenMCMFrame51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=1.23 peak_rss_kb=2790980 exit=0
6e91cc07b17c2fc89a44aa32440899d0f114a41d4b37c1352b8ac02ab6cef1de  HigherReconstruction/PaperJoins/Sec051OriginalChosenMCMFrameWithZero.lean
2658fa8f7511e02618ce076a2aacb1471e50ca8896c8df78a77dffae5844b4ae  build/objects/HigherReconstruction/PaperJoins/Sec051OriginalChosenMCMFrameWithZero.olean
```

### Sec081OriginalTotalAffineFamilySpecializesLiteralHc

```text
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.specializeOriginalFamilyEquation81' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.completeOriginalFamilyEquationAt81' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=1.32 peak_rss_kb=2387816 exit=0
cf27bea484a62c4ff558be7bed6c8182b6638fd8af21d37a36f24b6e9c8f1835  HigherReconstruction/PaperJoins/Sec081OriginalTotalAffineFamilySpecializesLiteralHc.lean
3a07bc94e2552f138b34240cf76256fd22cf8d437c22e75e5694955b5d545b2f  build/objects/HigherReconstruction/PaperJoins/Sec081OriginalTotalAffineFamilySpecializesLiteralHc.olean
```
