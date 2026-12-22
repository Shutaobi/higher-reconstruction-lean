# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Five separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec025COSAllArityActualHomTensorRetract

- Source SHA256: c2fd6539157fde3fec23ea9f2ae1f6ded97da1c091d8d09087dec3ba4e5fc07c
- Local compiled object SHA256: 42c2911373946f8d4ba6bc52cffd290fa859e33d5bdfc72cd04fb4270e6cf1aa

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualBarSlotBasis21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualHomTensorWords_retract21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualHomTensorWords_typedSupport21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec081D5OriginalAffineChartProjectorEntries

- Source SHA256: d47a2bb1c752c6852d751bcbaae02b36224f1debbe7f65e65badeba7f62b43b1
- Local compiled object SHA256: 64c710613e640951b938e5fc0a236ad6ea115d1f92a1f5a734cec657ff5a86a5

```text
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.originalLocalChartEndEntry22' depends on axioms: [propext,
 Quot.sound]
```

## Sec025COSActualGridTwoCogenerators

- Source SHA256: 326e839f6f5c94e1dcdd54bd2f6fe7fa9716aa5551d007bcb92d3e52828a3fed
- Local compiled object SHA256: 6a87d406f3d30e910a3f4515714ac0cc64847c912a348bf1ac0fd1cb05e6ca90

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOSGridTaylor_linear_binary21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOSGridSignedTaylor_eq_of_one_two21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOS_signedCogenerator_to_gridDG21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec051OriginalMCMCoefficientEnd

- Source SHA256: 823217c8ffed09704a0c4976a39b3c6ace2abf69ae4d084bbeaa94d610c545c2
- Local compiled object SHA256: 2204741e97882424dc80326c99d10522e65f7c25a29e22f5953f6bcc83e23f53

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.originalMCMFreeLocus51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.originalMCMCoefficientEnd51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.originalFiniteCoefficient51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec043OriginalLeftCohomRead

- Source SHA256: e5e5bf97110d91ccdae8a21cbb4d64b650a2360eebd78287c5f1eacd7e5fb64a
- Local compiled object SHA256: 5491ef578f9b2da055066d6892b78802b87ac8cb2876736b0a25ab947f038cca

```text
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalCohomRead43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalCohomRead_mk43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalCohomRead_left43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The original Hom tensors have a typed retract, the actual target Taylor expression uses its unary and binary cogenerators, and the original left action and MCM coefficient endomorphism reads have specified marked inputs. The local affine projector entry is a naturality calculation, not the global geometric comparison. Full original rho applicability, cohomological quasi-isomorphism, and chosen geometric identifications remain distinct.
