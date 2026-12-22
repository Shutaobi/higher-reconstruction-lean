# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Two separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec025COSDJCearlyAfterFormalB

- Source SHA256: df9b5da3feaeccf6960f895ae9a02582f6874059ac9236a85f672b3364c8cd4d
- Local compiled object SHA256: 659c9f5b3840d762ad215a122b3b540fd68059300cfccaeb3b43d350ac543678

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.originalCOS_colored_interior_cancels21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_dJ_whole_right_marked_block21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_dJ_whole_interior_marked_block21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_dJ_all_marked_blocks21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_context_preserves_span21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_raw_context_preserves_span21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSFixedHomIntegerProducer

- Source SHA256: 6cad7bfcd03d7f0e621340a22c025d17656e4ebeb12a2775e4cb4a4e81a0485d
- Local compiled object SHA256: 0fb2eda972cab5048e62e4398436c19d5e3c9b630521c8c1158e2b159124878a

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_fixedHom_d_preimage_integer21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_fixedHom_d_integer_of_read21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

All original marked-block positions and contextual span multiplication have been verified. The actual fixed-Hom preimage is homogeneous of the appropriate integer degree. Stability of all contextual unit relations, the quotient differential, and actual COS quasi-isomorphism applicability remain separate obligations.
