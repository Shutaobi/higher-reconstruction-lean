# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Three separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec025COSDJWholeLeftMarkedBlock

- Source SHA256: 682ce3d07cda662158fea1226d92793e59a0253ee4833abcdc7d33c0bc839d03
- Local compiled object SHA256: 7c469533814660d8f2a1a7d3674d0e8d2fe58b3161b8afd6452ff463715af23a

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_proper_split_mem_unitSpan21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.actual_insertAt_original_finite_row21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_disjoint_whole_row_in_idealImage21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_signed_marked_split_in_idealImage21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.actual_dJ_read_on_original_site_lists21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_marked_quotient_insertion_screen21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_marked_quotient_split_screen21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_dJ_markedEndpoints_mem21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_dJ_whole_left_marked_block21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec042OriginalBoothProjectionRead

- Source SHA256: 176ec286185a9edda1cf377bf41ac4212c75b08885ab2ae2a6d585f5de165951
- Local compiled object SHA256: 9fb566b4fc270a28699d4ff0a2155c7d2edb2b4128b6be4a2497e3e932d1e29a

```text
'HigherReconstruction.FiniteQuotient.ExactImage.originalBoothProjectionRead42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec081D5OriginalCechAugmentation

- Source SHA256: ca6eb2506d1af40a11bf02cb02597adf37ecc9640759ca5cc78af7d4b5f6bd00
- Local compiled object SHA256: c1cec4ef2e207dc9ec1cf1eaffe2127b81f02b9a2994d5274256536c944e90da

```text
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22.augmented_vertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22.onSections_freeOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22.onSections_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The original marked left-end word calculation closes that branch, not the full unit ideal. The Booth projection preserves the stated original degree-zero mark, and the Cech augmentation reads the actual source column and its action. The full geometric and homology identifications remain distinct obligations.
