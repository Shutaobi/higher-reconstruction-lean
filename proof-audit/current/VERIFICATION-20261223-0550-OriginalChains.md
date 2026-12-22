# Strict local verification: 2026-12-23

Lean 4.24.0; pinned inputs unchanged. Five separate strict warnings-as-errors module rebuilds. Partial local verification only; not Phase 1 acceptance or a full integration build.

## Sec043OriginalZeroPairZigzag

- Source SHA256: da8cf3ac43b8432784bca77f58bc9970bf7cf2341a7bdedd0eea7951f0d28bfe
- Local compiled object SHA256: 1326eb11161a05ad5cffe86c1d1d289653c5fcde26f6d489ce5dce6aca2081ef

```text
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalZeroMiddle_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalZeroZigzag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalZeroZigzag_mark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalZeroNoSimpleRight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSDJActualMarkedSiteExhaustion

- Source SHA256: dfe780a5751d3398434282c47d916134b5b61cda870d337c2b0b32232091828b
- Local compiled object SHA256: 82d236f221a0fdbcdb130593a13a4e50a6be36251e2f6130141a10d510a9ae61

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_native_marked_insertion_cases21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_native_marked_split_cases21' depends on axioms: [propext,
 Quot.sound]
```

## Sec043OriginalZeroFixedTaylor

- Source SHA256: af051ef4254ae36944d2c38a03a7f2497fe83906287bd369e271725989974574
- Local compiled object SHA256: 58aefa66f66569893e95f8ba0a57dffb0d110b2a0b625b4736ac38e92b9592ec

```text
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalTotalNontrivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalZeroFixedTaylor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec081D5OriginalClosedVertexCharacters

- Source SHA256: ac5b823144c4c24aa9ee4c9056d4b17f95e00ceec45ebb6b85a86f5ef25ef5f5
- Local compiled object SHA256: a43c6db1fa847fabb26746bea06e2e361812497358235825b6c1cb613cc32130

```text
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22.originalClosedVertexCharacters22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Sec025COSDJActualRangeComplete

- Source SHA256: 567e382107b088f4f5323c0517ce982e5142561e971b3d384bf75b3b97a2c0e7
- Local compiled object SHA256: 6e33ba17c23279db6967f10b9804f957e6a5dbf8b3eb8692e2b39f98e251d51e

```text
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_insertionSite_in_originalHom21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_splitSite_in_originalHom21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_wholeBlock_d_in_originalHom21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.actual_d_preserves_originalHom21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The marked insertion/split and whole-block differential preserve the original selected Hom range. Stability of the entire unit-ideal and the homology comparison are still separate obligations. The zero-unit zigzag and Taylor calculation are restricted to the genuine zero branch. The closed-vertex characters are source-side data, not an assertion of the geometric base-change and full marked comparison.
