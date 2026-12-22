import HigherReconstruction.GSTail
import HigherReconstruction.GSConverge

/-!
# Formal inverse theorem for endomorphisms tangent to the identity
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

variable {F : Free k J →ₐ[k] Free k J} (hF : ∀ x, Van 2 (x - F x))

include hF in
theorem filtered_letter (a : J) : Van 1 (F (letter k a)) := by
  have h := (letter_order k a).sub ((hF (letter k a)).mono (by decide))
  rwa [sub_sub_cancel] at h

include hF in
theorem improves {n : ℕ} {x : Free k J} (hx : Van n x) : Van (n+1) (x - F x) := by
  induction n generalizing x with
  | zero => exact (hF x).mono (by decide)
  | succ n ih =>
    rw [decompose (hx.mono (show 1 ≤ n+1 by omega)),map_sum,←Finset.sum_sub_distrib]
    refine van_sum fun a => ?_
    have ht := tail_van hx a
    have hs := (hF (letter k a)).prod ht
    have hu := (filtered_letter hF a).prod (ih ht)
    rw [Nat.add_comm 2] at hs
    rw [Nat.add_comm 1] at hu
    rw [map_mul,←sub_add_sub_cancel (letter k a * tail a x) (F (letter k a) * tail a x),
      ←sub_mul,←mul_sub]
    exact hs.add hu

def iterate (F : Free k J →ₐ[k] Free k J) (x : Free k J) : ℕ → Free k J
  | 0 => 0
  | n+1 => x + (iterate F x n - F (iterate F x n))

include hF in
theorem iter_diff (x : Free k J) (m n : ℕ) (hm : n ≤ m) :
    Van n (iterate F x m - iterate F x n) := by
  induction n generalizing m with
  | zero => exact Van.zero _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iterate,iterate,add_sub_add_left_eq_sub,sub_sub_sub_comm,←map_sub]
      exact improves hF (ih m (by omega))

include hF in
theorem inverse_eval (x : Free k J) : F (diag (iterate F x)) = x := by
  let y := diag (iterate F x)
  suffices hh : y = x + (y - F y) by
    have he : y - F y = y - x := (sub_eq_iff_eq_add'.mpr hh).symm
    exact sub_right_inj.mp he
  refine limit_unique (t:=iterate F x) (diag_gap (iter_diff hF x)) ?_
  intro n
  cases n with
  | zero => exact Van.zero _
  | succ n =>
    rw [iterate,add_sub_add_left_eq_sub,sub_sub_sub_comm,←map_sub]
    exact improves hF (diag_gap (iter_diff hF x) n)

include hF in
theorem tangent_bijective : Function.Bijective F := by
  refine ⟨?_,fun x => ⟨diag (iterate F x),inverse_eval hF x⟩⟩
  intro x y h
  apply sub_eq_zero.mp
  apply Van.zero_of_all
  intro n
  induction n with
  | zero => exact Van.zero _
  | succ n ih =>
    have t := improves hF ih
    rwa [map_sub,h,sub_self,sub_zero] at t

#print axioms tangent_bijective
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
