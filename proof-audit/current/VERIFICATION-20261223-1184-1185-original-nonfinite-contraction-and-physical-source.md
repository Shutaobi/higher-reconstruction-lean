# Strict verification: batches 1184–1185

Ten individual sources passed Lean 4.24.0 with warningAsError and standard kernel axioms only.

- Corollary 7.8 nonfinite branch, relative to original inputs: given the two true original contraction algebras and their given ordinary isomorphism, one left-side ordinary Brown--Wemyss Listed input and the two actual VdB/Booth one-sided marked models yield the unmarked path between the original closed-point thick dg categories. The same actual closed-point path, original split frames and the named A.5/DR inputs give the two original rings as isomorphic. The finite/isolated case is separate. This is not a claim of lifting the given isomorphism in the nonfinite branch, nor of deriving the geometric inputs from bare crepant geometry.
- The two primitive basic projectors, actual right-regular normalization, and finite/nonfinite locus identification use the same original contractions.
- Section 3.1: actual physical polynomial coproduct and primitive evaluation, including cut normalization, are now verified; the full physical Q identity and comparison/odd descent still require work.
- Section 5.3: literal original bimodule action is the opposite sandwich, with the inverse localization read on the actual fraction dual. The fixed-phi theorem and 3.1 conditional fixed-ambient theorem were independently imported and checked, as was the nonfinite closed-point theorem.
- Section 5.1: identity-marker coefficient target definitions on the original MCM object; final record transport pending.
- Section 8: natural right-cut action on the same original Hom/e column and completed first Cech kernel and label; not the whole simultaneous geometric family.

No full project build or Phase 1 acceptance is claimed.

## Exact independent observers

### FreshObserverLiteralFixedPhi53

```text
      ⇑mb '' HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalOrdinaryCentralK53 B bAR bLD FB
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.paperFixedPhiOnLiteralH0AndFullDualLines53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=24.73 peak_rss_kb=4150084 exit=0
```

### FreshObserverFixedAmbient31

```text
  A.SameProfile B ∧ A.SmallerIsomorphic B ∧ (Fintype.card I = Fintype.card J → Nonempty (R ≃ₐ[k] R'))
'HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw.actualGivenPerf_physical_signed_profile21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=99.53 peak_rss_kb=4157796 exit=0
```

### FreshObserverOriginalTwoContractions78

```text
  Nonempty (HigherReconstruction.Periodic.Cat.Path (L.B.full (L.G.thickOf κ)).world (L'.B.full (L'.G.thickOf κ')).world)
'HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.originalTwoContractionsClosedFromGivenPhi78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=2.25 peak_rss_kb=3220528 exit=0
```

## Individual strict verification receipts

### Sec078OriginalTwoContractionsClosedFromGivenPhi

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.originalTwoContractionsClosedFromGivenPhi78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=6.69 peak_rss_kb=3280776 exit=0
b950eea8f6ce651d6707b8c47dc4427e4be03109ab1c90258ebb82570ee98290  HigherReconstruction/PaperJoins/Sec078OriginalTwoContractionsClosedFromGivenPhi.lean
a479f5ad89524e61c4ce7c26e47274cc3d69f463a886b0d5c41b6291b8982bd6  build/objects/HigherReconstruction/PaperJoins/Sec078OriginalTwoContractionsClosedFromGivenPhi.olean
```

### Sec078OriginalContractionAlgebraLociFromVdBPushSingleBW

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.originalContractionAlgebraBranch78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=9.41 peak_rss_kb=3234448 exit=0
47c6174fbb84ba91d61b528287ed8f3715cb4588e9563e905b06fc0127c1913f  HigherReconstruction/PaperJoins/Sec078OriginalContractionAlgebraLociFromVdBPushSingleBW.lean
fd7b29bf8f8c5b43de391b80a04dfcb6bcda7af317bfd6a25e2ecddc48b07b19  build/objects/HigherReconstruction/PaperJoins/Sec078OriginalContractionAlgebraLociFromVdBPushSingleBW.olean
```

### Sec078SameClosedPointPathToTwoActualEquationsOneA5

```text
'HigherReconstruction.ResidueDual.Node.Chart.Equation.originalClosedPathToActualRings78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=23.48 peak_rss_kb=3849544 exit=0
c6507b8a8e54fa78555bf9ebec04384a3429c2b7c2934e3ad7c3866fe591c8bd  HigherReconstruction/PaperJoins/Sec078SameClosedPointPathToTwoActualEquationsOneA5.lean
e89961827e31a4f1d10efa5bf938320ec7270767035989c5fe441cda46f9895e  build/objects/HigherReconstruction/PaperJoins/Sec078SameClosedPointPathToTwoActualEquationsOneA5.olean
```

### Sec051GenericLiteralIdentityCechTarget

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.literalIdentityCechTarget51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=1.62 peak_rss_kb=2837644 exit=0
97253d4b7581dad9c26e98a9473ee95b71e20b2b97a09e020d55c479f42b9eee  HigherReconstruction/PaperJoins/Sec051GenericLiteralIdentityCechTarget.lean
54b2780eba11289a05476c8a5ded94378f5eefc67d954ce7b0423a640a56a0fb  build/objects/HigherReconstruction/PaperJoins/Sec051GenericLiteralIdentityCechTarget.olean
```

### Sec051OriginalMCMIdentityCechTarget

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.originalMCMLiteralCechTarget51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=2.56 peak_rss_kb=2845764 exit=0
564584a2fc82b9fc14cb2e22e6bb9d592bde1f35229853cf1625b96a87b008a4  HigherReconstruction/PaperJoins/Sec051OriginalMCMIdentityCechTarget.lean
5b0d71ad4a6d5298717262fa9a5bc13c9ba681729457e14a9d2b456833293b8a  build/objects/HigherReconstruction/PaperJoins/Sec051OriginalMCMIdentityCechTarget.olean
```

### Sec031CF9PhysicalPolynomialCoproductAndPrimitive

```text
'HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalCuts31.cut_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalCuts31.cut_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalCuts31.primitive_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalCuts31.primitive_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=5.87 peak_rss_kb=2853664 exit=0
d811cd7957baa9872e8da821b4c42e144f409bd78ce01ffc1b985dd5a696c248  HigherReconstruction/PaperJoins/Sec031CF9PhysicalPolynomialCoproductAndPrimitive.lean
1995556bf78d74356b67faa56638087b926f4470093315167856a796643f06f2  build/objects/HigherReconstruction/PaperJoins/Sec031CF9PhysicalPolynomialCoproductAndPrimitive.olean
```

### Sec053LiteralH0HHCoefficientOppositeSandwich

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.literalReindexedOrdinarySandwich53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=11.10 peak_rss_kb=4162684 exit=0
6279d57e4391a6ec7582a0a04e63cf3d561ee69b14609c6168621ab7e0c384c6  HigherReconstruction/PaperJoins/Sec053LiteralH0HHCoefficientOppositeSandwich.lean
675b69fcbe3a416fa557073a9c6b6cdf1bf5985ec2efce0560773edf7cc85b85  build/objects/HigherReconstruction/PaperJoins/Sec053LiteralH0HHCoefficientOppositeSandwich.olean
```

### Sec081OriginalBoothHomRightCutNaturality

```text
'HigherReconstruction.FiniteQuotient.Corner.originalRightPost22' depends on axioms: [propext, Quot.sound]
'HigherReconstruction.FiniteQuotient.Corner.originalRightCutPost22' depends on axioms: [propext, Quot.sound]
'HigherReconstruction.FiniteQuotient.Corner.originalRightCutReturns22' depends on axioms: [propext, Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.originalRightCutInSameImage22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=2.32 peak_rss_kb=4017964 exit=0
ab01a201e84ce28cc555eeff3f3aa1357d8a00fcee1c191375c1502c8322e57a  HigherReconstruction/PaperJoins/Sec081OriginalBoothHomRightCutNaturality.lean
a1fae69cffe31952d02902089c1310ce1e18d65bd7d7b4e97a9b3b40a6039310  build/objects/HigherReconstruction/PaperJoins/Sec081OriginalBoothHomRightCutNaturality.olean
```

### Sec081OriginalCompletedFirstKernelAndLabel

```text
'HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.originalCompletedFirstKernelAndLabel22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=37.87 peak_rss_kb=2862168 exit=0
ac2cbfe028155e747df646e8c17fb81a5a0cc30583bd40bd5b32eb944c821c89  HigherReconstruction/PaperJoins/Sec081OriginalCompletedFirstKernelAndLabel.lean
c7616e89f2b5642d1d031abaa0bc4fbcc51f8f29235ac906929da2cbb0e5fc8e  build/objects/HigherReconstruction/PaperJoins/Sec081OriginalCompletedFirstKernelAndLabel.olean
```

### Sec078ActualRightRegularFullWOriginalSimple

```text
'HigherReconstruction.PeifferBar.Adjoined.originalRightRegular78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.originalRightRegularForm78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.originalRightRegularDegree78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.originalRightRegularDifferential78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.originalRightRegularSimple78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=4.48 peak_rss_kb=2333036 exit=0
439be033c4db4d389560a7d465fca5d714347c0f0fbcc08dbd053e00a1c7e2ce  HigherReconstruction/PaperJoins/Sec078ActualRightRegularFullWOriginalSimple.lean
d3737e83d65cbee7b2dc88579e988f5e729c2e5307bc7a9a72acb1bcfd1c0d7d  build/objects/HigherReconstruction/PaperJoins/Sec078ActualRightRegularFullWOriginalSimple.olean
```
