import HigherReconstruction.GYOrder

/-!
# Uniform order estimates and the coefficientwise limit of a stable tower
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Substitution
variable {K : Type u} [Fintype J] [Fintype K]

omit [Fintype J] in
theorem van_zero (k J : Type u) [Field k] (n : ℕ) : Van n (0 : Free k J) :=
  fun _ _ => map_zero _

omit [Fintype J] in
theorem van_smul (r : k) {n} {x : Free k J} (hx : Van n x) : Van n (r • x) := by
  intro w hw
  rw [map_smul,hx _ hw,smul_zero]

omit [Fintype K] in
theorem van_sum {n} {t : J → Free k K} (h : ∀ a, Van n (t a)) : Van n (∑ a, t a) := by
  intro w hw
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => h a _ hw

omit [Fintype K] in
theorem van_step {f t : J → Free k K} (hf : ∀ a, Van 1 (f a)) {n}
    (ht : ∀ a, Van n (t a)) : Van (n+1) (∑ a, f a * t a) := by
  rw [Nat.add_comm]
  exact van_sum fun a => (hf a).prod (ht a)

def diag (t : ℕ → Free k J) : Free k J := fromList fun w => c k w (t (w.length+1))

theorem diag_gap {t : ℕ → Free k J} (h : ∀ m n, n ≤ m → Van n (t m - t n)) (n : ℕ) :
    Van n (diag t - t n) := by
  intro w hw
  rw [map_sub,diag,fromList_eval]
  have hg := h n (w.length+1) (by omega) w (by omega)
  rw [map_sub] at hg
  exact sub_eq_zero.mpr (sub_eq_zero.mp hg).symm

omit [Fintype J] in
theorem limit_unique {t : ℕ → Free k J} {x y : Free k J}
    (hx : ∀ n, Van n (x - t n)) (hy : ∀ n, Van n (y - t n)) : x=y := by
  apply sub_eq_zero.mp
  apply Van.zero_of_all
  intro n
  have h := (hx n).sub (hy n)
  rwa [sub_sub_sub_cancel_right] at h

#print axioms van_step
#print axioms diag_gap
#print axioms limit_unique
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
