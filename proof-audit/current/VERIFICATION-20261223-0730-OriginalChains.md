# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Four separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec025COSGenuinePositiveBarInsertionRead

- Source SHA256: 95261857ef60b6a62a046237b623ae6924dac14e2fe7ff2b7d6dc60d99f8bea1
- Local compiled object SHA256: 3f8b35a375dfd5c65f8a58eb61f3283da5a9047a2dfd2d0bd9b95dc8aa3028ce

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualPositiveSignedBar_range21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualPositiveSignedBar_read21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSExternalTrueReducedCoalgebraTwoRead

- Source SHA256: cf294cecd1a9f85ec951b935bf38f4575e4196cee6d52208200ce72b45ed540d
- Local compiled object SHA256: 4a779597382c7a2170e0f8c8f027d0722d64965a327e2b3feaf8c066ea0f5661

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOSTwoCogenerators_expand21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOS_two_read_of_external_reduced_coalgebra21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSTrueVertexCoproductTwoReads

- Source SHA256: 9ee63c0c42baed8ca8beca104e585e3d4efc8cfcc103c597ad34ba0bde063632
- Local compiled object SHA256: 7b2627d3ab6c1e9c8d6e372810f79a07bc16a1584421b9280ed2f445f625da15

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOSColoredCoproduct_read21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualCOSColoredCutRead_map21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec051OriginalPeifferLocalLHIngress

- Source SHA256: 9ae4732fe5285e7a85d77538903479c11c336cffc39791d45ba15647e80477af
- Local compiled object SHA256: 0a97ded6d367a3f6b1a886014fc4d4a60945a854e49e17152de54a1aede5c20f

```text
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferCoordinates51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferBasisRead51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferWeight51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferLHFibre51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferUpRead51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Actual positive path insertion and the specified reduced coalgebra comparison have been verified; the original colored coproduct reads along the true intermediate-object sum. The original Peiffer local LH ingress constructs and reads the specified forward fiber. Applying the external bar-unit result to the genuine model, and the complete original reconstruction, are separate obligations.
