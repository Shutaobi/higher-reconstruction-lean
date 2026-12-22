import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! For the ordered exterior derivative of the original A.5 wedge,
column 0 records the omitted direction and column i.succ the
differentiated original arc. Swapping precisely these columns fixes
all remaining first-derivative factors and reverses the sign. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31OriginalA5OrderedSymmetricSlot_cancel31 {m : ℕ} (i : Fin m)
    (H : Fin (m+1) → Fin (m+1) → ℝ) (hH : ∀ a b, H a b = H b a)
    (W : Fin m → Fin (m+1) → ℝ) :
    (∑ σ : Equiv.Perm (Fin (m+1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (H (σ 0) (σ i.succ) *
        ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j (σ j.succ))) = 0 := by
  let c : Equiv.Perm (Fin (m+1)) := Equiv.swap 0 i.succ
  let ε (σ : Equiv.Perm (Fin (m+1))) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let P (σ : Equiv.Perm (Fin (m+1))) : ℝ :=
    ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j (σ j.succ)
  let F (σ : Equiv.Perm (Fin (m+1))) : ℝ := ε σ * (H (σ 0) (σ i.succ) * P σ)
  have hneg (σ : Equiv.Perm (Fin (m+1))) : F (σ*c) = -F σ := by
    have hsign : ε (σ*c) = -ε σ := by
      change ((Equiv.Perm.sign (σ * Equiv.swap 0 i.succ) : ℤ) : ℝ) =
        -((Equiv.Perm.sign σ : ℤ) : ℝ)
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero i).symm]
      simp [Units.val_mul, Int.cast_mul]
    have hpair : H ((σ*c) 0) ((σ*c) i.succ) = H (σ 0) (σ i.succ) := by
      simpa only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using hH (σ i.succ) (σ 0)
    have hprod : P (σ*c) = P σ := by
      change (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j ((σ*c) j.succ)) =
        ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j (σ j.succ)
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j.succ ≠ i.succ := fun hj' => (Finset.mem_erase.mp hj).1
        ((Fin.succ_injective m) hj')
      rw [Equiv.Perm.mul_apply, show c j.succ = j.succ from
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hji]
    change ε (σ*c) * (H ((σ*c) 0) ((σ*c) i.succ) * P (σ*c)) =
      -(ε σ * (H (σ 0) (σ i.succ) * P σ))
    rw [hsign, hpair, hprod, neg_mul]
  have he : (∑ σ, F (σ*c)) = ∑ σ, F σ := (Equiv.mulRight c).sum_comp F
  have hsum : (∑ σ, F σ) = -(∑ σ, F σ) := calc
    (∑ σ, F σ) = ∑ σ, F (σ*c) := he.symm
    _ = ∑ σ, -F σ := Finset.sum_congr rfl (fun σ _ => hneg σ)
    _ = _ := Finset.sum_neg_distrib
  change (∑ σ, F σ) = 0
  linarith only [hsum]

#print axioms cf31OriginalA5OrderedSymmetricSlot_cancel31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
