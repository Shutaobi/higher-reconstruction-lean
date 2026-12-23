# Theorem 5.3: original fixed-phi ring consequence, relative formal verification

Nine additional formal source modules in batches 1186–1187 passed Lean 4.24.0 with warningAsError and standard kernel axioms only. The central declaration was independently imported and its type and axiom list were observed.

## Original statement verified at the terminal

Given two original Orders, the literal H0 algebra isomorphism phi, actual original AR and Stacks inputs, IW, LH, derived BCL, same-source COS, the two original Booth sites and their actual nonpositive cohomology comparisons, the two own coefficient fibres, the original model classifications and presentations, and the named actual geometric/formality comparison inputs, matching the two cyclic ternary lines in unreduced full-dual ordinary HH^3 gives:

1. One full quotient dg zigzag whose H0 map is the specified phi, pointwise.
2. The whole original dg singularity-category path.
3. The path on the original closed-point categories, and contact of the original equations.
4. An isomorphism of the original complete local rings.

The reverse implication of the fixed-phi criterion was separately verified in Sec053PaperFixedPhiOnLiteralH0AndFullDualLines. We do not assert that arbitrary ring isomorphisms imply equality for a preselected phi; the ring isomorphism itself need not realize phi.

The three smaller actual same-site steps and their one-z composition are formal, not assumptions of the final implication. The finite original ordinary HH coefficient singleton is also formal; the consumer preserving the original physical contraction isomorphism has a separate successful strict probe pending formal archival.

## Remaining scope

The precise original geometric and shared physical CF/DR inputs are still explicit; this is not yet the entire manuscript Phase 1 certificate. The canonical intrinsic local cohomology comparison, original unmarked primitive Morita route, full physical polynomial/odd/Laurent Q law and cross-field comparison, and actual common nonflat D5 family and complete integration must still be checked. No internal obligation is silently declared as external.

Additional checked facts: original small graph nil origin; genuine two-sided numerator sandwich; actual natural VdB sections equivalence from the exact same original sections map bijectivity and k-linearity.

## Fresh independent observer

```text
HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalMatchedFullDualLinesGiveTheTwoRings53.{z}
  {k R M : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [AddCommGroup M]
  [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (A : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order k R M) [Algebra k A.S] [Module A.S M]
  [IsScalarTower k A.S R] [IsScalarTower A.S R M] [IsScalarTower k A.S M] {R' N : Type} [CommRing R'] [Algebra k R']
  [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
  [IsScalarTower k R' N] [IsAdicComplete (IsLocalRing.maximalIdeal R') R']
  (B : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order k R' N) [Algebra k B.S] [Module B.S N]
  [IsScalarTower k B.S R'] [IsScalarTower B.S R' N] [IsScalarTower k B.S N] [CharZero k] {I J : Type} [Fintype I]
  [Fintype J] [DecidableEq I] [DecidableEq J] {E : HigherReconstruction.ResidueDual.Node.Chart.Equation k I R}
  {E' : HigherReconstruction.ResidueDual.Node.Chart.Equation k J R'} {K : HigherReconstruction.Periodic.Cat.Perfect k}
  {m : HigherReconstruction.ResidueDual.Node.Chart.Morse k} {kw : Type} [Field kw] [CharZero kw] {Zf : Type z}
  [Field Zf] [LinearOrder Zf]
  (phi :
    (HigherReconstruction.FiniteQuotient.Standard.C R M).A k ≃ₐ[k]
      (HigherReconstruction.FiniteQuotient.Standard.C R' N).A k)
  (aAR : A.ARAt A.model) (aLD : A.stacksAt) (bAR : B.ARAt B.model) (bLD : B.stacksAt)
  (iw : HigherReconstruction.PeifferBar.NCCR.IW.Criterion k)
  (roots : HigherReconstruction.HHPrimitive.Block.RootCondition k)
  (lh : HigherReconstruction.HHPrimitive.Anchor.Local.LHInput k)
  (bcl : HigherReconstruction.PeifferBar.NCCR.BCL.NativeBCL k)
  (sa : HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite E M K m)
  (sb : HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite E' N K m)
  (ha : ∀ i ≤ 0, Function.Bijective ⇑((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
  (hb : ∀ i ≤ 0, Function.Bijective ⇑((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
  (cos :
    let F :=
      HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferLHFibre51
        ((HigherReconstruction.FiniteQuotient.Standard.C R M).data k) lh;
    HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.ordinaryCOSForSameModel43
      (HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferMinimal51
        ((HigherReconstruction.FiniteQuotient.Standard.C R M).data k) F)
      ⋯)
  (FA :
    HigherReconstruction.HHPrimitive.Anchor.Local.Fibre
      (HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferCoordinates51
        ((HigherReconstruction.FiniteQuotient.Standard.C R M).data k)))
  (FB :
    HigherReconstruction.HHPrimitive.Anchor.Local.Fibre
      (HigherReconstruction.PeifferBar.Adjoined.MinimalIngress.originalPeifferCoordinates51
        ((HigherReconstruction.FiniteQuotient.Standard.C R' N).data k)))
  (oa : HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E sa.sg sa.Γ)
  (ob : HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E' sb.sg sb.Γ)
  {P : HigherReconstruction.PointRecovery.Morita.Hoch.Panels k} (cA : (E.split m).normalized.chart.Presentation P)
  (cB : (E'.split m).normalized.chart.Presentation P)
  (μ : HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.Analytic Zf kw)
  (D : HigherReconstruction.ResidueDual.Node.Chart.Core k)
  (ch : HigherReconstruction.Moser.AffineZariski.ChevalleyOpen k)
  (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
  (graph : HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.COS41 kw)
  (dr :
    (E.split m).normalized.o.isSome = true →
      HigherReconstruction.OddRoof.Taylor.Prism.DRComponentInput kw (E.split m).normalized.residual)
  (hA5 :
    HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.A5 μ (E.orderA5 m)
      (E.paletteA5 m kw))
  (dr' :
    HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.DR22 (E.paletteA5 m kw) (E.orderA5 m)
      (HigherReconstruction.ResidueDual.Node.Chart.OneWidth.width (E.split m).normalized.residual)) :
  (let a := HigherReconstruction.FiniteQuotient.Standard.actual k;
    let b := HigherReconstruction.FiniteQuotient.Standard.actual k;
    let F := A.pack.chart;
    let G := B.pack.chart;
    have u :=
      HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.literalOriginalCechHHMark53 F A.supporting 3;
    have v :=
      HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.literalOriginalCechHHMark53 G B.supporting 3;
    have ma := (F.phiStar (F.reindex a) a 3).trans u;
    have mb := (G.phiStar (G.reindex b) b 3).trans v;
    have theta := (u.symm.trans ((F.reindex a).phiStar (G.reindex b) phi 3)).trans v;
    ⇑theta ''
        (⇑ma ''
          HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalOrdinaryCentralK53 A aAR aLD FA) =
      ⇑mb ''
        HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalOrdinaryCentralK53 B bAR bLD FB) →
    (∃ z,
        ∀
          (x :
            HigherReconstruction.HHPrimitive.COS.H
              (HigherReconstruction.PeifferBar.Adjoined.full
                ((HigherReconstruction.FiniteQuotient.Standard.C R M).data k))
              0),
          (HigherReconstruction.PeifferBar.Adjoined.fullH0
                ((HigherReconstruction.FiniteQuotient.Standard.C R' N).data k))
              ((z.equiv 0) x) =
            phi
              ((HigherReconstruction.PeifferBar.Adjoined.fullH0
                  ((HigherReconstruction.FiniteQuotient.Standard.C R M).data k))
                x)) ∧
      Nonempty (HigherReconstruction.Periodic.Cat.Path sa.sg sb.sg) ∧
        Nonempty
            (HigherReconstruction.Periodic.Cat.Path
              (HigherReconstruction.Periodic.Cat.closedWorld sa.sg (sa.Γ (R ⧸ IsLocalRing.maximalIdeal R)))
              (HigherReconstruction.Periodic.Cat.closedWorld sb.sg (sb.Γ (R' ⧸ IsLocalRing.maximalIdeal R')))) ∧
          HigherReconstruction.Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R')
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalMatchedFullDualLinesGiveTheTwoRings53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=5.35 peak_rss_kb=4275228 exit=0
```

## Strict source/object verification receipts

### Sec053TwoBoothSitesFullPathOfZigzag

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalTwoBoothSitesFullPathOfZigzag53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=22.30 peak_rss_kb=4094992 exit=0
d44ac6c9830ec713b3464dbdf979fd6f8f58cb55bf40f00d31114031c82077bb  HigherReconstruction/PaperJoins/Sec053TwoBoothSitesFullPathOfZigzag.lean
477c51ca6fa0a970c5e48a04413b10dc9e276b94c4b3988eb9ddcd5dfcad819a  build/objects/HigherReconstruction/PaperJoins/Sec053TwoBoothSitesFullPathOfZigzag.olean
```

### Sec053TwoBoothSitesReadResidues

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalTwoBoothSitesReadResidues53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=3.40 peak_rss_kb=4152248 exit=0
2560d0a795eb4c59019ea08f945ec70e30100ddfc5d7c21d30d79db9d4738e3b  HigherReconstruction/PaperJoins/Sec053TwoBoothSitesReadResidues.lean
a548ba990d167e956f234bf49c4e33989ad166810343653591e973f223a31fed  build/objects/HigherReconstruction/PaperJoins/Sec053TwoBoothSitesReadResidues.olean
```

### Sec053TwoOrderEquationsFromRead

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalTwoOrderEquationsFromRead53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=3.00 peak_rss_kb=3907136 exit=0
1d4c3bd9a418891871d730f88f7bc8746b8040a425c4f7e3288a7280049e8b14  HigherReconstruction/PaperJoins/Sec053TwoOrderEquationsFromRead.lean
fa0d2aa595689bdc4123f10be5984c7ee5dcfa1da1fcb5c237a5663ce1e99ae2  build/objects/HigherReconstruction/PaperJoins/Sec053TwoOrderEquationsFromRead.olean
```

### Sec053RingFromTwoActualBoothSitesGivenZigzag

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalRingsOfTwoActualBoothSitesAndZigzag53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=4.88 peak_rss_kb=4224920 exit=0
026c482ff0a97eea517174af48a970e85f7fec50da144c163625b943c72c326a  HigherReconstruction/PaperJoins/Sec053RingFromTwoActualBoothSitesGivenZigzag.lean
89ac2aea340bbb93cabec12972f6c981e248a5576efcbd2390b6e2a14ec305b5  build/objects/HigherReconstruction/PaperJoins/Sec053RingFromTwoActualBoothSitesGivenZigzag.olean
```

### Sec053ActualFixedPhiMatchingFullDualLinesGivesOriginalRings

```text
@originalMatchedFullDualLinesGiveTheTwoRings53 : ∀ {k R M : Type} [inst : Field k] [inst_1 : CommRing R]
  [inst_2 : Algebra k R] [inst_3 : IsLocalRing R] [inst_4 : IsNoetherianRing R] [inst_5 : IsDomain R]
  [inst_6 : AddCommGroup M] [inst_7 : Module R M] [inst_8 : Module.Finite R M] [inst_9 : Module k M]
  [inst_10 : IsScalarTower k R M] [inst_11 : IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
  [inst_12 : Algebra k A.S] [inst_13 : Module A.S M] [inst_14 : IsScalarTower k A.S R] [inst_15 : IsScalarTower A.S R M]
  [inst_16 : IsScalarTower k A.S M] {R' N : Type} [inst_17 : CommRing R'] [inst_18 : Algebra k R']
  [inst_19 : IsLocalRing R'] [inst_20 : IsNoetherianRing R'] [inst_21 : IsDomain R'] [inst_22 : AddCommGroup N]
  [inst_23 : Module R' N] [inst_24 : Module.Finite R' N] [inst_25 : Module k N] [inst_26 : IsScalarTower k R' N]
  [inst_27 : IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N) [inst_28 : Algebra k B.S] [inst_29 : Module B.S N]
  [inst_30 : IsScalarTower k B.S R'] [inst_31 : IsScalarTower B.S R' N] [inst_32 : IsScalarTower k B.S N]
  [inst_33 : CharZero k] {I J : Type} [inst_34 : Fintype I] [inst_35 : Fintype J] [inst_36 : DecidableEq I]
  [inst_37 : DecidableEq J] {E : Equation k I R} {E' : Equation k J R'} {K : Cat.Perfect k} {m : Morse k} {kw : Type}
  [inst_38 : Field kw] [inst_39 : CharZero kw] {Zf : Type u_1}, ⋯
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalMatchedFullDualLinesGiveTheTwoRings53' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=8.80 peak_rss_kb=4365708 exit=0
dcce8e3de20c8507e76b6c78d8ebaeb547ab8ca0ae83928e89e5aa2670f5fd59  HigherReconstruction/PaperJoins/Sec053ActualFixedPhiMatchingFullDualLinesGivesOriginalRings.lean
1fc22f6f5e3100b730af38fc161207ce9681bd8fd60aa5e5770183427a0eccf4  build/objects/HigherReconstruction/PaperJoins/Sec053ActualFixedPhiMatchingFullDualLinesGivesOriginalRings.olean
```

### Sec054FiniteOriginalCoefficientSingleton

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.ordinaryHHZeroOfOmega54' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC.originalTernaryLineFinite54' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=4.97 peak_rss_kb=3514668 exit=0
555632b6225f1de5c789b24aa88ddabb625a1fa948f1f7e963d3662593cd112f  HigherReconstruction/PaperJoins/Sec054FiniteOriginalCoefficientSingleton.lean
3af8c9f1c550fd0271ddd45e1ac3d5402bfd5a02e466c6ce8f425930e180c110  build/objects/HigherReconstruction/PaperJoins/Sec054FiniteOriginalCoefficientSingleton.olean
```

### Sec051GenericCechSideChangeOfSandwich

```text
'HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.cechRecordSidesOfSandwich51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=1.80 peak_rss_kb=2843276 exit=0
dcfd536650f61498a7efab8ccf359ff05ac245c45738cc6ec7e8ffd70eb39e67  HigherReconstruction/PaperJoins/Sec051GenericCechSideChangeOfSandwich.lean
ac0f0fce4190a5deacd0513212c2b18935a8d7a11b7535a43cad710f0270a2a3  build/objects/HigherReconstruction/PaperJoins/Sec051GenericCechSideChangeOfSandwich.olean
```

### Sec025OriginalSmallGraphActualOriginNil

```text
'HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart.originalKellerCoordinate_nilAtSameUntwistedPoint25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=8.74 peak_rss_kb=2778028 exit=0
6e8d3087beb3dfcdcb4155fa36bd2b4be439e55b481d95e4330c5c9d2689d61f  HigherReconstruction/PaperJoins/Sec025OriginalSmallGraphActualOriginNil.lean
462459d2e91e5e140f9699c446e24f3240c79a8b0625ff96a02395be1a2062b8  build/objects/HigherReconstruction/PaperJoins/Sec025OriginalSmallGraphActualOriginNil.olean
```

### Sec078CanonicalVdBPushendOnSections

```text
'HigherReconstruction.D5ActualAffine.OriginalCurveMark.originalSectionsEndRing78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.D5ActualAffine.OriginalCurveMark.originalVdBSectionsEquiv78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HigherReconstruction.D5ActualAffine.OriginalCurveMark.originalVdBSectionsEquiv_apply78' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=10.22 peak_rss_kb=2649380 exit=0
ccd3e256cf069ff1898a454885b3e0e37a35f1ca8969690333c724b676880742  HigherReconstruction/PaperJoins/Sec078CanonicalVdBPushendOnSections.lean
e1fba0f79205958e8cfccb00973163ad3d2ba3f934d73aa9338214abd5da4a8b  build/objects/HigherReconstruction/PaperJoins/Sec078CanonicalVdBPushendOnSections.olean
```
