import D5ActualBoolLinearIncidenceElimination
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-! The first element is regular in the ambient domain, and the
literal second element is regular on its exact quotient if its free
polynomial read is nonzero. No alternate chart or faithful flatness
hypothesis is inserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
variable (k : Bool) (a b : R)

private def boolIncidenceNonzeroEval : MvPolynomial Bool R →+* R :=
  MvPolynomial.eval₂Hom (RingHom.id R) (fun j => if j = k then 0 else b + 1)

theorem boolLinearIncidence_rel_ne_zero : boolLinearIncidenceRel k a b ≠ 0 := by
  let f := boolIncidenceNonzeroEval k b
  have h : Bool.not k ≠ k := by cases k <;> decide
  have hDep : f (MvPolynomial.X (Bool.not k)) = b + 1 := by
    change boolIncidenceNonzeroEval k b (MvPolynomial.X (Bool.not k)) = b + 1
    rw [boolIncidenceNonzeroEval, MvPolynomial.eval₂Hom_X', if_neg h]
  have hFree : f (MvPolynomial.X k) = 0 := by
    change boolIncidenceNonzeroEval k b (MvPolynomial.X k) = 0
    rw [boolIncidenceNonzeroEval, MvPolynomial.eval₂Hom_X', if_pos rfl]
  have hC (c : R) : f (MvPolynomial.C c) = c := MvPolynomial.eval₂Hom_C _ _ _
  have hf : f (boolLinearIncidenceRel k a b) = 1 := by
    rw [boolLinearIncidenceRel, map_sub, map_add, map_mul, hDep, hFree, hC, hC]
    ring
  intro z
  exact one_ne_zero (hf.symm.trans ((congrArg f z).trans (map_zero f)))

theorem boolLinearIncidence_first_mul_inj :
    Function.Injective (fun x : MvPolynomial Bool R => boolLinearIncidenceRel k a b * x) := by
  intro x y hx
  exact mul_left_cancel₀ (boolLinearIncidence_rel_ne_zero k a b) hx

theorem boolLinearIncidence_second_mul_inj (z : MvPolynomial Bool R)
    (h : boolLinearIncidenceEval k a b z ≠ 0) :
    Function.Injective (fun x : BoolLinearIncidenceQuot k a b =>
      boolLinearIncidenceMk k a b z * x) := by
  intro x y hx
  apply (boolLinearIncidence_equiv k a b).injective
  let f := boolLinearIncidenceForward k a b
  change f x = f y
  have eq : f (boolLinearIncidenceMk k a b z * x) =
      f (boolLinearIncidenceMk k a b z * y) := congrArg f hx
  change boolLinearIncidenceForward k a b (boolLinearIncidenceMk k a b z * x) =
      boolLinearIncidenceForward k a b (boolLinearIncidenceMk k a b z * y) at eq
  rw [map_mul, map_mul, boolLinearIncidenceForward_mk] at eq
  exact mul_left_cancel₀ h eq

#print axioms boolLinearIncidence_rel_ne_zero
#print axioms boolLinearIncidence_first_mul_inj
#print axioms boolLinearIncidence_second_mul_inj
end HigherReconstruction.D5ActualAffine
end
