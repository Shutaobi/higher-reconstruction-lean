import HigherReconstruction.XZBarContract

/-!
# d²=0 on the normalized bar

Use the extra degeneracy to propagate the vanishing by word length.
The proof uses the actual differential on the outer bimodule,
including the augmented arity-one calculation.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem Cbar_diff_left (p : ℤ) (w : List ℤ) (hw : 0 ∉ w) :
    barDiff (Cbar (elem (k := k) p w 0)) = Cbar (barDiff (elem p w 0)) := by
  cases w with
  | nil => rw [Cbar_empty,map_sub,diff_empty,diff_empty,map_zero,sub_zero]
  | cons a w =>
    have ha : a≠0 := fun h => hw (List.mem_cons.mpr (.inl h.symm))
    rw [Cbar_pos _ _ ha]
    cases w with
    | nil => exact (Cbar_diff_single _ _).symm
    | cons b w =>
      exact (Cbar_clean (n := (a::b::w).length-1) (by simp)
        (clean_diff (.basis _ _ _ hw rfl))).symm

theorem sq_left (p : ℤ) {v : Outer k} (hv : barDiff (barDiff v) = 0) :
    barDiff (barDiff (ol p v)) = 0 := by rw [ol_diff,map_smul,ol_diff,hv,map_zero,smul_zero,smul_zero]
theorem sq_right (r : ℤ) {v : Outer k} (hv : barDiff (barDiff v) = 0) :
    barDiff (barDiff (ort r v)) = 0 := by rw [ort_diff,map_smul,ort_diff,hv,map_zero,smul_zero,smul_zero]

theorem diff_sq_cell (w : List ℤ) (hw : 0 ∉ w) :
    barDiff (barDiff (unitCell (k := k) w)) = 0 := by
  induction w with
  | nil => rw [diff_cell,dBar_zero,map_zero]
  | cons a w ih =>
    have ha : a≠0 := fun h => hw (List.mem_cons.mpr (.inl h.symm))
    have hn : 0 ∉ w := fun h => hw (List.mem_cons_of_mem a h)
    have he : H (elem (k := k) a w 0) = unitCell (a::w) := by simp [unitCell,ha]
    have hs := sq_left a (ih hn)
    rw [ol_cell] at hs
    have hc := Cbar_diff_left (k := k) a w hn
    rw [Cbar_apply,Cbar_apply,map_add,hs,map_zero,add_zero,he] at hc
    exact add_right_cancel (hc.trans (zero_add _).symm)

theorem diff_sq_outer (p : ℤ) (w : List ℤ) (r : ℤ) (hw : 0 ∉ w) :
    barDiff (barDiff (elem (k := k) p w r)) = 0 := by
  have h := sq_left p (sq_right r (diff_sq_cell (k := k) w hw))
  rw [ort_cell,ol_elem,mu_zero,one_smul,add_zero] at h
  exact h

theorem diff_sq {n : ℕ} {v : Outer k} (hv : Clean n v) :
    barDiff (barDiff v) = 0 := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',add_zero]
  | smul c _ h => simp only [map_smul,h,smul_zero]
  | basis p w r hw _ => exact diff_sq_outer _ _ _ hw

#print axioms diff_sq
#print axioms diff_sq_cell
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
