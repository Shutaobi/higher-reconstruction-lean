import HigherReconstruction.PaperJoins.Sec053PaperFixedPhiOnLiteralH0AndFullDualLines
import HigherReconstruction.PaperJoins.Sec054FiniteOriginalCoefficientSingleton
import HigherReconstruction.NBCommon

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
open FixedPhi.Ordinary

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

/-- Normalize both chart images using only the injection back into the actual
target's ordinary Hochschild group.  The three maps need not be additive. -/
private theorem finiteMarkedImages54 {S T X Y : Type*}
    (a : S → X) (b : T → Y) (theta : X → Y) (back : Y → T)
    (inj : Function.Injective back) (onlyT : Subsingleton T)
    {p : Set S} {q : Set T} {s : S} {t : T} (hp : p = {s}) (hq : q = {t}) :
    theta '' (a '' p) = b '' q := by
  simp only [hp, hq, Set.image_singleton]
  exact congrArg (fun y : Y => ({y} : Set Y)) (inj (onlyT.elim _ _))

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
/-- In the application γR, γU are exactly the two originalMarkedContraction78
quotient reads, and φcon is the input map, not an automorphic modification.
Neither the two Ginzburg presentations nor the BW list occurs. -/
theorem originalFiniteContractionFixedPhi54
    {D D' : Type} [Ring D] [Ring D'] [Algebra k D] [Algebra k D']
    (γR : D ≃ₐ[k] Stable R M) (φcon : D ≃ₐ[k] D') (γU : D' ≃ₐ[k] Stable R' N)
    (hf : Module.Finite k D)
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
    ∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, γU.symm ((actual (T:=R') (M:=N) k).symm
          (fullH0 ((C R' N).data k) (z.equiv 0 x))) =
        φcon (γR.symm ((actual (T:=R) (M:=M) k).symm
          (fullH0 ((C R M).data k) x))) := by
  let a := actual (T:=R) (M:=M) k
  let b := actual (T:=R') (M:=N) k
  let c := γR.trans a
  let d := γU.trans b
  let phi := (c.symm.trans φcon).trans d
  letI : Module.Finite k (Stable R M) := (finite_change γR).mp hf
  letI : Module.Finite k (Stable R' N) := (finite_change (φcon.trans γU)).mp hf
  have finiteHH : Subsingleton (HH B.pack.chart.actions 3) := ordinaryHHZeroOfOmega54 B.pack.chart B.pack.chart.omega_zero
  letI := A.active
  letI := B.active
  let FA := originalPeifferLHFibre51 ((C R M).data k) lh
  let FB := originalPeifferLHFibre51 ((C R' N).data k) lh
  let G := B.pack.chart
  let mb := (G.phiStar (G.reindex b) b 3).trans (literalOriginalCechHHMark53 G B.supporting 3)
  have hz := (paperFixedPhiOnLiteralH0AndFullDualLines53 A B phi aAR aLD bAR bLD
    iw roots lh bcl sa sb ha hb cos FA FB).mpr (by
      exact finiteMarkedImages54 _ _ _ (fun y => mb.symm y) mb.symm.injective finiteHH
        (originalTernaryLineFinite54 A aAR aLD FA) (originalTernaryLineFinite54 B bAR bLD FB))
  obtain ⟨z,hz⟩ := hz
  refine ⟨z,fun x => ?_⟩
  change d.symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
    φcon (c.symm (fullH0 ((C R M).data k) x))
  rw [hz x]
  exact d.symm_apply_apply _

#print axioms originalFiniteContractionFixedPhi54
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
