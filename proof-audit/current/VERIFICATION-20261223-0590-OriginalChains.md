# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Three separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec081D5OriginalSixPhysicalCornerSmall

- Source SHA256: 01b5262876f6636aac0b9de0a6212351c7f69bda8698059599a44f8a1f7b05ed
- Local compiled object SHA256: 3ab84d6a16a1025a205257062359de03fe25d3cf12483d270b52af6f8417ac26

```text
'HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction.originalSixPhysicalCornerSmall22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSLocalUnitIntegerHomogeneous

- Source SHA256: b46a067d644f97cd28e6dfb683314eba2073556d39f0d07b0b80c3348dbc31e9
- Local compiled object SHA256: ebeedddee5e73da8b6879712a9d1a8a7c8d216b59cefb232e34561739a87079f

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.macroIntDegree_eta21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_integer_projection_preserves_unitSpan21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_integer_projection_on_original_quotient21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSOriginalRawSquareTransport

- Source SHA256: 5cd8e5dc3f3484027cbcb9d2a12ccca1ce364b372049f90816355eb1702f9560
- Local compiled object SHA256: e74f51c299dc22636bdab572986a03d4a872a9f616478502d63f9384d1125fc2

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.SelectedBarTransport21.renameWords_insertion21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.SelectedBarTransport21.original_W_reindexed_minimal21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.SelectedBarTransport21.original_W_raw_square21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The original local-unit span preserves integer projections and the reindexed bar differential squares to zero on the actual raw algebra. Descent to the normalized quotient and its homology comparison remain separate obligations. The physical corner smallness criterion is conditional on the stated source characters, scalar quotient and nilpotent kernel; geometric applicability is not claimed.
