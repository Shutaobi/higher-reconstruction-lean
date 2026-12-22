import HigherReconstruction.GCApprox

/-!
# Continuity and the exact first-letter formula after passing to the limit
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

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

variable (i : J) (x z : Free k J)

theorem D_first {n : ℕ} (hx : Van (n+1) x) : Van n (D i x z) := by
  have h := (depth_to_D i x z n).add (depth_total i x z hx (Van.zero z) n)
  rwa [sub_add_cancel] at h

theorem D_second {n : ℕ} (hz : Van n z) : Van n (D i x z) := by
  have h := (depth_to_D i x z n).add (depth_second i x z hz n)
  rwa [sub_add_cancel] at h

theorem gap {v : ℕ} (hz : Van v z) (n : ℕ) :
    Van (v+n) (D i x z - partialD i n x z) := by
  have h := (depth_to_D i x z (v+n)).add (depth_stable i x z hz (v+n) n (by omega))
  rwa [sub_add_sub_cancel] at h

theorem D_expand : D i x z = tail i x * z + ∑ a : J, D i (tail a x) (z * letter k a) := by
  refine limit_unique (t:=fun n => partialD i n x z) (depth_to_D i x z) ?_
  intro n
  dsimp only
  cases n with
  | zero => exact Van.zero _
  | succ n =>
    rw [partialD,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    apply van_sum
    intro a
    rw [Nat.add_comm n 1]
    exact gap i _ _ ((letter_order k a).mul_l z) n

#print axioms D_expand
#print axioms D_first
#print axioms D_second
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
