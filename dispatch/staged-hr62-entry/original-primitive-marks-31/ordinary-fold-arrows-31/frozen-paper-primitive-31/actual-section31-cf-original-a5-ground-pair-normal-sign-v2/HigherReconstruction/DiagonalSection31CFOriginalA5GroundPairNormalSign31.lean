import HigherReconstruction.DiagonalSection31CFOriginalA5GroundPairCoordinates31
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! In the two-ground-point collar the exact scale column is the unit
at the inserted second label l+1. The inherited ground minor deleting
it is the identity. With the outward normal placed first, its sign is
the original A.5 (a) sign for m'=2. The aerial block is unchanged and
is even-dimensional; no arbitrary corner producer is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

variable {n : ℕ}

def cf31A5GroundPairNormalMatrix (l : Fin n) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if i = l.succ then 1 else 0)
    (fun k => if l.predAbove i = k then 1 else 0) j

theorem cf31A5GroundPairNormalMatrix_read31
    {b : ℕ} (l : Fin n) (x : Chart ℝ b n) (ρ : ℝ) (i : Fin (n+1)) :
    cf31A5GroundPairExpand l x ρ (.inr i) =
      cf31A5GroundPairNormalMatrix l i 0 * ρ +
        ∑ k : Fin n, cf31A5GroundPairNormalMatrix l i k.succ * x (.inr k) := by
  have hr : (∑ k : Fin n, cf31A5GroundPairNormalMatrix l i k.succ * x (.inr k)) =
      x (.inr (l.predAbove i)) := by
    rw [Finset.sum_eq_single (l.predAbove i)]
    · simp [cf31A5GroundPairNormalMatrix]
    · intro k _ hk
      simp [cf31A5GroundPairNormalMatrix, Ne.symm hk]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hr]
  by_cases hi : i = l.succ
  · subst i
    simp [cf31A5GroundPairExpand, cf31A5GroundPairNormalMatrix, add_comm]
  · simp [cf31A5GroundPairExpand, cf31A5GroundPairNormalMatrix, hi]

theorem cf31A5GroundPairNormalMatrix_det31 (l : Fin n) :
    (cf31A5GroundPairNormalMatrix l).det = (-1 : ℝ) ^ (l.val + 1) := by
  let M := cf31A5GroundPairNormalMatrix l
  have hminor : M.submatrix l.succ.succAbove (0 : Fin (n+1)).succAbove =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    change (if l.predAbove (l.succ.succAbove i) = j then (1 : ℝ) else 0) = _
    by_cases hi : i ≤ l
    · rw [Fin.succAbove_succ_of_le _ _ hi, Fin.predAbove_castSucc_of_le _ _ hi]
      rw [Matrix.one_apply]
    · have hi' : l < i := lt_of_not_ge hi
      rw [Fin.succAbove_succ_of_lt _ _ hi', Fin.predAbove_succ_of_le _ _ hi'.le]
      rw [Matrix.one_apply]
  change M.det = _
  rw [Matrix.det_succ_column M 0, Finset.sum_eq_single l.succ]
  · rw [hminor, Matrix.det_one]
    simp [M, cf31A5GroundPairNormalMatrix]
  · intro i _ hi
    simp [M, cf31A5GroundPairNormalMatrix, hi]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem cf31A5GroundPair_outwardSign31 (l : Fin n) :
    -(cf31A5GroundPairNormalMatrix l).det = (-1 : ℝ) ^ (l.val * 2 + l.val + 2) := by
  have hp : l.val * 2 + l.val + 2 = l.val + (l.val + 1) * 2 := by omega
  have hs : (-1 : ℝ) ^ ((l.val + 1) * 2) = 1 := by
    rw [show (l.val + 1) * 2 = 2 * (l.val + 1) from Nat.mul_comm _ _, pow_mul]
    norm_num
  rw [cf31A5GroundPairNormalMatrix_det31, hp,
    pow_add (-1 : ℝ) l.val ((l.val + 1) * 2), hs, mul_one,
    pow_succ (-1 : ℝ) l.val]
  ring

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairNormalMatrix_read31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairNormalMatrix_det31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPair_outwardSign31
