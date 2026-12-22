import HigherReconstruction.GSLiftJac

/-!
# The cyclic derivative with a marked insertion: honest finite-depth approximations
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

/-- For a cut w = p i q of a monomial x, the output term is q z p.  The depth cutoff
bounds the prefix p, not the total length of x. -/
def partialD (i : J) : ℕ → Free k J → Free k J → Free k J
  | 0, _, _ => 0
  | n+1, x, z => tail i x * z + ∑ a : J, partialD i n (tail a x) (z * letter k a)

def D (i : J) (x z : Free k J) : Free k J := diag (fun n => partialD i n x z)

variable (i : J) (x z : Free k J)

theorem depth_second {j : ℕ} (hz : Van j z) (n : ℕ) : Van j (partialD i n x z) := by
  induction n generalizing x z with
  | zero => exact van_zero _ _ _
  | succ n ih =>
    rw [partialD]
    exact (hz.mul_l _).add (van_sum fun a => ih _ _ (hz.mul_r (letter k a)))

theorem depth_total {u v : ℕ} (hx : Van (u+1) x) (hz : Van v z) (n : ℕ) :
    Van (u+v) (partialD i n x z) := by
  induction n generalizing x z u v with
  | zero => exact van_zero _ _ _
  | succ n ih =>
    cases u with
    | zero => rw [zero_add];exact depth_second i x z hz _
    | succ u =>
      rw [partialD]
      apply ((tail_van hx i).prod hz).add
      apply van_sum
      intro a
      rw [Nat.succ_add]
      exact ih _ _ (tail_van hx a) (hz.prod (letter_order k a))

theorem depth_stable {v : ℕ} (hz : Van v z) (m n : ℕ) (hm : n ≤ m) :
    Van (v+n) (partialD i m x z - partialD i n x z) := by
  induction n generalizing x z v m with
  | zero =>
    rw [partialD,sub_zero,add_zero]
    exact depth_second i x z hz _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [partialD,partialD,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
      refine van_sum fun a => ?_
      rw [←Nat.add_assoc,Nat.add_right_comm]
      exact ih _ _ (hz.prod (letter_order k a)) m (by omega)

theorem depth_to_D (n : ℕ) : Van n (D i x z - partialD i n x z) :=
  diag_gap (t:=fun m => partialD i m x z)
    (fun m j h => by simpa only [zero_add] using depth_stable i x z (Van.zero z) m j h) n

#print axioms depth_total
#print axioms depth_to_D
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
