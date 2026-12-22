import HigherReconstruction.D5GeoCartan
import HigherReconstruction.D5GeoMirror
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! The literal degree-five product and its derivative have a common
root exactly on one of the actual D5 reflection hyperplanes. -/
open Polynomial
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

private theorem familyF_factor_at_index (b : Vec K) (i : Index) :
    familyF b = (X - C (b i ^ 2)) *
      ∏ j ∈ Finset.univ.erase i, (X - C (b j ^ 2)) := by
  classical
  unfold familyF
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem actualFamilyF_eval_product (b : Vec K) (y : K) :
    (familyF b).eval y = ∏ i, (y - b i ^ 2) := by
  simp only [familyF, eval_prod, eval_sub, eval_X, eval_C]

theorem actualFamilyF_derivative_at_factor (b : Vec K) (i : Index) :
    (familyF b).derivative.eval (b i ^ 2) =
      ∏ j ∈ Finset.univ.erase i, (b i ^ 2 - b j ^ 2) := by
  rw [familyF_factor_at_index b i]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]

theorem actualFamilyF_common_root_iff_equal_squares (b : Vec K) :
    (∃ y : K, (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0) ↔
      ∃ i j : Index, i ≠ j ∧ b i ^ 2 = b j ^ 2 := by
  classical
  constructor
  · rintro ⟨y, hF, hD⟩
    rw [actualFamilyF_eval_product, Finset.prod_eq_zero_iff] at hF
    obtain ⟨i, _, hi⟩ := hF
    have hy : y = b i ^ 2 := sub_eq_zero.mp hi
    rw [hy, actualFamilyF_derivative_at_factor, Finset.prod_eq_zero_iff] at hD
    obtain ⟨j, hj, hij⟩ := hD
    exact ⟨i, j, (Finset.mem_erase.mp hj).1.symm, sub_eq_zero.mp hij⟩
  · rintro ⟨i, j, hij, hs⟩
    refine ⟨b i ^ 2, ?_, ?_⟩
    · rw [actualFamilyF_eval_product, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, sub_self _⟩
    · rw [actualFamilyF_derivative_at_factor, Finset.prod_eq_zero_iff]
      exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, sub_eq_zero.mpr hs⟩

theorem actualFamily_same_square_iff_reflection_sign (x y : K) :
    x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have h' : (x - y) * (x + y) = 0 := by
      calc
        _ = x ^ 2 - y ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h' with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (calc
        x = (x + y) - y := by ring
        _ = -y := by rw [h₂, zero_sub])
  · rintro (rfl | rfl)
    · rfl
    · exact neg_sq y

theorem actualFamilyF_common_root_iff_mirror (b : Vec K) :
    (∃ y : K, (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0) ↔ Mirror b := by
  rw [actualFamilyF_common_root_iff_equal_squares]
  simp only [Mirror, actualFamily_same_square_iff_reflection_sign]

#print axioms actualFamilyF_eval_product
#print axioms actualFamilyF_derivative_at_factor
#print axioms actualFamilyF_common_root_iff_equal_squares
#print axioms actualFamilyF_common_root_iff_mirror
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
