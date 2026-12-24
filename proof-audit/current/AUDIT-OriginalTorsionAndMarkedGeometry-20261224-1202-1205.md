# Higher reconstruction: independent local proof audit, 2026-12-24 (1202–1205)

This is a follow-up to the preceding 1195–1201 audit. Eleven strict local proof modules on pinned Lean 4.24.0 passed with their exact source and compiled-object SHA-256 verified. Only the Lean sources and compact audit are published. There is no assertion of a clean full project build or completion of the whole manuscript. Standard-only axiom output does not discharge explicit premises.

## Scope and limits

- §3.1: the original odd bar defect restricts to zero, so it lies in the true restriction kernel; this **does not** prove its vanishing. The exact no-grading-input criterion identifies the suspended first closedness condition with the physical Q2 equation. The original physical empty-source component is the full Clifford product on all PBW words/exponents; positive-source rows satisfy strict unit normalization. A combined fresh import verified those statements in 1205. Proof of the actual singleton Q2 vanishing, higher directed identities and complete original MC/DR maps is still required.
- §5.1: literal original J-power Ext-stage representatives and transition/kernel, original centre to base scalar support and two-sided action, actual Čech layers and naturality. On a supplied actual injective resolution segment the H1 of the original powers-torsion complex is naturally isomorphic to the unreduced Čech module, with boundary kernel, surjectivity and sandwich naturality verified. No regularity of the element is assumed. This still must be tied to the original intrinsic local-cohomology/categorical Ext presentation and chosen original coefficient module; it is not an independent proof of all old categorical Mathlib APIs.
- §7.8: same original two contractions, the finite branch preserves given phi using actual documented singleton COS input; the nonfinite branch supplies an unmarked equivalence, not a lift of arbitrary phi. The full conclusion on original complete bases is now a named formal source; fresh import passed 1203 (6.82s).
- §8: actual marked Cartan arrows and original coefficients determine strict raw ring-map equality and negative BCL read; after the genuine two scalar changes the same raw reads agree. This does not identify the actual geometrically defined Gamma End map q_R or prove its bijectivity, and does not establish the full original kappa marking across the nonflat family.

## Exact strict local receipts

Batch | Source module | Source SHA-256 | Object SHA-256
---|---|---|---
1202 | `Sec031OriginalOddBarDefectInTrueRestrictionKernel` | `f87dc6727d12569a6cdc75571b72074db1b58599eae714219d89f2b9666088f0` | `c7961aebe38d0f86b50d7aaa8118fa508d9329b0d32fb3d2209039ac504ca4d9`
1202 | `Sec078OriginalTwoContractionsBasesAfterDocumentedSingleton` | `4804599fa32712fcf01e644b8816baaefeed48965211ead92d5022ea7aa81651` | `2c53b27f7f7d6b16567c3ba56b03f1d922729b043f740534e1474739458f9804`
1202 | `Sec081OriginalStrictRawFromKarArrowsAndBCLNegative` | `a77d5103e70edbee9868bc0e579dd7c8943577654df81f0c0d3c6c2b2760df13` | `ef45aa8f006718fe6f8abcd97948592f7846a5b4e290f23304eadd052ae5f4e6`
1203 | `Sec031OriginalPhysicalQ2CriterionNoGradeInput` | `e55c69c432235269742c8b985261921e6e124bcb24909aef8332690cc7865872` | `1c0e8e8098504c9157def41586c2893c6f787ac974586e491cd6ef3c04be6d53`
1203 | `Sec051AllOriginalJPowerExtStageFractionsAndKernel` | `c9f5bb010a876cf708aab3dcfbcfd6e183a592f7bcef8c80d59bcd0c68c9657c` | `5fbebff3008dd93da0a8a575f3f964c7f0189d98887a9407eaccbfbda0c20377`
1203 | `Sec051OriginalCentreScalarSupportAndSandwich` | `e966a5c394b8ee4e02f557fdc0c306f911c0d76c57d70a66e1ebe019a1dbf6e9` | `cfdf30ca4c36c4c56258d26f6ee4d02ee2f2a6c6e8d3fb48ad7853cb35a7f9b4`
1203 | `Sec081GenuineMarkedRawAfterArcAndCompletion` | `5f9041223b9cf2ad0beb7d5c810f30301446421b5c161f9e7a1a8b4bd6fc020b` | `68f9d8c12f1c410a9455a0ba6135d88501663138ade5a96f0a04aad472c5e769`
1204 | `Sec031OriginalOddEmptySourceIsFullCliffordProduct` | `c08f0275b1d5b2a963d0049564602733e4a4f21fabea97c21f75bef035f9f39a` | `413ce220915674f9569bd406acd0089e2e03d46a7cd12e72f8c8ea8d0ebaaa09`
1204 | `Sec031OriginalPositiveOddRowsPreserveStrictUnit` | `ea36b832a5fb08902389a9833ed22788e98f113637ae0314622197772e7f1dba` | `bc755ba2cba35f5e9755a904d4997b41ad84626ba55d8c023aab3c63f6ff59e1`
1205 | `Sec051OriginalCenterToBaseCechSameLayersAndAction` | `1714ae44cdb04df8c11d05beccff5b84ee6d00acffd6ad62fd25ad3ef54d85b6` | `262726c66f2cd8ef3482d44dfc21a0a656d4b7f5ba38042e7e2385e7d597e1b0`
1205 | `Sec051OriginalTorsionComplexH1ToCechAndSandwich` | `dfca767da92e6c22784c9d19689f4e75003c032984faf2c394e5f6a40566eeae` | `31fc06c86afc461af9c8d046de7e3e9dc3d968f902bec2230b075b69aad9c355`

All eleven passed strict local compilation with standard-only reported axioms. Aggregate jobs 1202–1204 included separate failing experiments, and 1205's aggregate returned 0. The whole stage-one gate is not accepted.
