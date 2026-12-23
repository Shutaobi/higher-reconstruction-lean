# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Six separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec053SameOriginalCobarIntegerSlicesInternal

- Source SHA256: 1bca0751aa06b95c1c2aff4e38dd900e6da81c29b1bef36311473f8336f22170
- Local compiled object SHA256: 0d4693fefe0cd57e5a60441f7346b8a2e7fa39660ff9e5b2436b9f217b066f2f

```text
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalQuotientSlices_internal53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.sameModelQuotientSlices_internal53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec053OneObjectActualTaylorUnitSpanDescent

- Source SHA256: a318676db2a66c12a90193a2e199a6878938d6faaabc638790814b6f7f97245b
- Local compiled object SHA256: f0dab9c393776114bedc42c10e8752eb8f0ff40282c3c454dcbfc53aea818cb9

```text
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalChosenTaylorLift_word53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalTaylorUnitSpan_le53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalTaylorQuotRead_cls53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalTaylorQuotRead_unique53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalTaylorPost_product53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec053OriginalSingleObjectSignedCOSGenerator

- Source SHA256: 319816564968ffed00dcf4fc7cd3316886d1c8602dc48adf2e95b930c3bee6bf
- Local compiled object SHA256: 84438089774ad39d34ba7fd986f943235c01ae0404de80217c723407c3329473

```text
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.chosenGenerator_mark53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.chosenGenerator_strict53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.chosenGenerator_grade53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC.originalSignedCobarGeneratorEquation53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec053SameOriginalQNegativeQBoundaries

- Source SHA256: 6d1d5c6ba84ffea55b14612bb38a4621e427381f40b33aa3263c1de9e2eec1f1
- Local compiled object SHA256: 051f05be4b078900815b1314b2dde6c8c5609f5ec464d4a2e1f4093f8be4a870

```text
'HigherReconstruction.HHPrimitive.COS.OneObjectCobarSigns.signedCobarClosed_iff53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectCobarSigns.signedCobarBoundary_iff53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OneObjectCobarSigns.signedCobarClass_zero_iff53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec042OriginalBoothEvalArrowHomotopy

- Source SHA256: 1f6a56c6b57c2158747a3419d5c2ac6d213411a908ab6017c97da5d817903ed3
- Local compiled object SHA256: dc71cb9c46da7cdb72e28483b5ff80f780fa33f36f05653098df0c5b9373fbc8

```text
'HigherReconstruction.Periodic.Cat.originalBoothEvalArrowHomotopy42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec031CFTrueNonlinearBilateralCell

- Source SHA256: e9a1d8d2eb0b3375d033fb4b13e6b73e7b4e24f38e23fe2ddb71b3aad3e68be9
- Local compiled object SHA256: fbc565d8d5372b4f7b2a53795e14c8d06271e2dd981903a298656942bb80a287

```text
'HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.NativeBilateralCell31.original_B_nonlinear_euler_square31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The original one-object graded quotient, Taylor unit descent, signed generator identities and opposite differential boundaries are verified on their stated inputs. The evaluator arrow homotopy and a nonzero nonlinear source coefficient of the original CF data are separately verified. Neither the entire one-object adjunction nor target CF integration nor complete Phase 1 is asserted.
