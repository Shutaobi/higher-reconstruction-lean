import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

private theorem readOrdinaryIsoAtH0_53 {k : Type*} [Field k] {X Y X' Y' : Type*} [Ring X] [Ring Y]
    [Ring X'] [Ring Y'] [Algebra k X] [Algebra k Y] [Algebra k X'] [Algebra k Y']
    (a : X ≃ₐ[k] X') (b : Y ≃ₐ[k] Y') (p : X' ≃ₐ[k] Y') (x : X') (y : Y') :
    b.symm y = ((a.trans p).trans b.symm) (a.symm x) ↔ y = p x := by
  change b.symm y = b.symm (p (a (a.symm x))) ↔ _
  rw [a.apply_symm_apply]
  exact b.symm.injective.eq_iff

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

variable {R' N : Type} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar

variable [CharZero k] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Equation k I R} {E' : Equation k J R'} {K : Cat.Perfect.{0,1} k} {m : Morse k}



set_option maxRecDepth 14000 in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Both sides of the original fixed-phi criterion on the literal H-zero quotient
algebras: the zigzag realizes the given phi itself, and the map on ordinary HH
is computed over this phi on the two actual reread parameter charts. -/
theorem paperFixedPhiOnLiteralH0AndFullDualLines53
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iw : NCCR.IW.Criterion k)
    (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (ha : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
    (hb : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
    (cos : letI := A.active
           let F := originalPeifferLHFibre51 ((C R M).data k) lh
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :
    ∀ (FA : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
      (FB : letI := B.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R' N).data k))),
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) =
        phi (fullH0 ((C R M).data k) x)) ↔
    let a := actual (T:=R) (M:=M) k
    let b := actual (T:=R') (M:=N) k
    let F := A.pack.chart
    let G := B.pack.chart
    let u := literalOriginalCechHHMark53 F A.supporting 3
    let v := literalOriginalCechHHMark53 G B.supporting 3
    let ma := (F.phiStar (F.reindex a) a 3).trans u
    let mb := (G.phiStar (G.reindex b) b 3).trans v
    let theta := (u.symm.trans ((F.reindex a).phiStar (G.reindex b) phi 3)).trans v
    theta '' (ma '' originalOrdinaryCentralK53 A aAR aLD FA) =
      mb '' originalOrdinaryCentralK53 B bAR bLD FB := by
  intro FA FB
  let a := actual (T:=R) (M:=M) k
  let b := actual (T:=R') (M:=N) k
  let s := (a.trans phi).trans b.symm
  let F := A.pack.chart
  let G := B.pack.chart
  let X := originalOrdinaryCentralK53 A aAR aLD FA
  let Y := originalOrdinaryCentralK53 B bAR bLD FB
  let ia := originalCechHHMark53 F A.supporting 3
  let ib := originalCechHHMark53 G B.supporting 3
  let e := F.phiStar G s 3
  let h := paperFixedPhiOnTwoOriginalBoothSites53 A B s aAR aLD bAR bLD iw roots
    lh bcl sa sb ha hb cos FA FB
  have h₀ : (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) = phi (fullH0 ((C R M).data k) x)) ↔
      (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, b.symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        s (a.symm (fullH0 ((C R M).data k) x))) := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z, fun x => (readOrdinaryIsoAtH0_53 a b phi _ _).mpr (hz x)⟩
    · rintro ⟨z,hz⟩
      exact ⟨z, fun x => (readOrdinaryIsoAtH0_53 a b phi _ _).mp (hz x)⟩
  have mid := actualMarkedImageIff53 ia ib e ((ia.symm.trans e).trans ib)
    (fun x => congrArg (fun w => ib (e w)) (ia.symm_apply_apply x)) X Y
  exact h₀.trans <| h.trans <| mid.trans <|
    (literalMarkedParameterSquare53 F G a b phi 3
      (literalOriginalCechHHMark53 F A.supporting 3)
      (literalOriginalCechHHMark53 G B.supporting 3) X Y).symm

#print axioms paperFixedPhiOnLiteralH0AndFullDualLines53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
