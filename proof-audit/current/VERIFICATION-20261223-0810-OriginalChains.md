# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Four separate strict module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec025COSFirstCohomologyIsoOriginalUnitData

- Source SHA256: c87d91ce6e4a38368075ec0a7929c4aa6465d67f60ad639d538697ec97269306
- Local compiled object SHA256: 697fb0e354c84ea65c2fb62a72c5b86ac4a2ccf77a401fdbd094313262e22f98

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.originalCOS_physicalUnaryCycles21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.originalCOS_unitData_from_physical_cohom_iso21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSOrdinaryNestedOuterTaylorAccessor

- Source SHA256: 731006999945c548c718d8931c57a6ccf3e4562f1eb22073a8b59580a726c928
- Local compiled object SHA256: 42c9f89283d0062a72e96cd956731c0237028c556a8a2903271def62a7d84cc3

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualOrdinaryCOS_pastedOuterTaylor_native21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSActualBinaryUnitHomogeneousVectors

- Source SHA256: 06c3f722a9c40080f778220c8d1684ba421f98d80ad11edd5ac7de89c3c95743
- Local compiled object SHA256: bf017a7c17803e585a301032b01eeb587856a5466a79c47feceffadb44f0f342

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.actualOrdinaryCOS_binaryUnits_on_true_Hom21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec051OriginalPeifferLHModelTransition

- Source SHA256: fe0f5d97e20ea50f251e482bcf9c1874ee0a05ca3b1390f3706006935958f665
- Local compiled object SHA256: 8f0131626f80898115779e70ab4d951ba0fcb7e218d1dac6e44aefe763dfe290

```text
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferMinimal51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferTransition51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The specified unary cohomology isomorphism supplies the original UnitData; the actual outer Taylor read and units on homogeneous vectors use the original operation model. The specified Peiffer model transition uses that same native model. The genuine external functor application and full LH transfer are distinct verification obligations.
