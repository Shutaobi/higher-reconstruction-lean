import HigherReconstruction.BarDesuspension
import HigherReconstruction.PeifferLiteralNativeTaylorGammaVacuumSign

/-! Explicit inverse-suspension sign at the actual native basis, with the original cycle transport. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










section Twist
variable {J : Type u}
open BarDesuspension

private theorem actualPhaseThree (g : J → ℤ) (a b c : J)
    (ha : g a = -1) (hb : g b = -1) :
    BarDesuspension.phase g [a,b,c] = (-3 : ℤ) := by
  simp [BarDesuspension.phase,ha,hb]

/-- The original selected output is twisted before applying its same
original unary map; no separately transferred operation is introduced. -/
theorem actual_native_inverseSuspension_three (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F := (presentation W).taylorQ T.t
    F (letter (BarDesuspension.twist T.M.g T.M.m [a,b,c])) = -(F (letter (T.M.m [a,b,c]))) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  have hp : BarDesuspension.phase T.M.g [a,b,c] = (-3 : ℤ) := actualPhaseThree T.M.g a b c ha hb
  have hs : koszulSign k (-3) = (-1 : k) := by
    rw [show (-3 : ℤ) = (-1) + 2 * (-1) from by decide, BarDesuspension.sign_even, BarDesuspension.sign_neg_one]
  change F (letter (BarDesuspension.twist T.M.g T.M.m [a,b,c])) = -(F (letter (T.M.m [a,b,c])))
  rw [BarDesuspension.twist,hp,hs,neg_one_smul,map_neg,map_neg]
end Twist

section SameChoice
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

/-- The canonical BKS two-term model from the same Choice reads the
inverse-suspended actual basis value on the original dg cycles. -/
def ActualBKSBasisClaim (t : (balanced W).Choice)
    (x y z : W.words.fragment.H0) (r : W.Q) : Prop :=
  ∃ (q : W.piece 1) (hq : W.d q.val = 0),
    q.val = r ∧ (TwoTerm.minimal (p.coefficient t) t).val x y z =
      p.e (Periodic.cls (full W) (-1) (BarRead.word W (actualVacuumCycle W q hq)))

private theorem actualBKSBasisClaim_of (t : (balanced W).Choice)
    (x y z : W.words.fragment.H0) (r r' : W.Q)
    (h : ActualVacuumCoefficientClaim W p t x y z r) (hs : r' = -r) :
    ActualBKSBasisClaim W p t x y z r' := by
  obtain ⟨q,hq,hv,hc⟩ := h
  have hn : W.d (-q).val = 0 := by
    change W.d (-q.val) = 0
    rw [map_neg,hq,neg_zero]
  refine ⟨-q,hn,?_,?_⟩
  · exact (congrArg (fun v : W.Q => -v) hv).trans hs.symm
  · change -((p.coefficient t).cycle t).val x y z = _
    exact (congrArg Neg.neg hc).trans (actualVacuumCoefficient_neg W p q hq).symm
end SameChoice

open BarDesuspension in
theorem actual_native_bks_sameChoice_basis (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    ActualBKSBasisClaim W i.read t x y z (F (letter (BarDesuspension.twist T.M.g T.M.m [a,b,c]))) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let t := actualPeifferTaylorChoice i
  exact actualBKSBasisClaim_of W i.read t x y z
    (F (letter (T.M.m [a,b,c]))) (F (letter (BarDesuspension.twist T.M.g T.M.m [a,b,c])))
    (actual_native_raw_gamma_coefficient i a b c ha hb hc)
    (actual_native_inverseSuspension_three i a b c ha hb)

#print axioms actual_native_inverseSuspension_three
#print axioms actual_native_bks_sameChoice_basis
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
