import HigherReconstruction.PaperJoins.Sec053FixedPhiFromLocalLHAndDerivedBCL
import HigherReconstruction.NQBooth
import HigherReconstruction.IJIW

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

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
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Fixed phi on two literal geometric sites. Each nonpositive input is tested on the
specified dg composite to the actual image of the free-column generator. Its target
period is obtained from the unrolled MF on that same object, not from a unit in Q. -/
theorem paperFixedPhiOnTwoOriginalBoothSites53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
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
      ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) ↔
    let jA := originalCechHHMark53 A.pack.chart A.supporting 3
    let jB := originalCechHHMark53 B.pack.chart B.supporting 3
    let theta := (jA.symm.trans (A.pack.chart.phiStar B.pack.chart φ 3)).trans jB
    theta '' (jA '' originalOrdinaryCentralK53 A aAR aLD FA) =
      jB '' originalOrdinaryCentralK53 B bAR bLD FB := by
  let ba : Booth (full ((C R M).data k)) (sa.sg.B.endDG (sa.f sa.Q)) :=
    ⟨sa.src.f.thenMap (sa.arrow.endMap sa.Q), ha⟩
  let bb : Booth (full ((C R' N).data k)) (sb.sg.B.endDG (sb.f sb.Q)) :=
    ⟨sb.src.f.thenMap (sb.arrow.endMap sb.Q), hb⟩
  exact paperFixedPhiFromTwoOriginalRestrictions53 A B φ aAR aLD bAR bLD
    (A.finite_length iw) (B.finite_length iw) roots lh bcl
    (sa.sg.B.endDG (sa.f sa.Q)) (sb.sg.B.endDG (sb.f sb.Q))
    ba (sa.original.at_period sa.image (sa.f sa.Q))
    bb (sb.original.at_period sb.image (sb.f sb.Q)) cos

#print axioms paperFixedPhiOnTwoOriginalBoothSites53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
