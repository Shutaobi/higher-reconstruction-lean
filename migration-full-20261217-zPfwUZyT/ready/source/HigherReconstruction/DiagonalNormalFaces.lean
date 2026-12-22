import HigherReconstruction.DiagonalNormalDegree
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

def lead {X : Type} (v : Fin (n+1) → X) : Fin n → X := fun i => v i.castSucc

theorem collapse_lt (i j : Fin n) (v : Fin (n+1) → A) (h : j < i) :
    collapse i v j = v j.castSucc := by
  rw [collapse,Function.update_of_ne (ne_of_lt h),keptWord,dif_neg (ne_of_lt h),keep_cast i j h]

theorem collapse_gt (i j : Fin n) (v : Fin (n+1) → A) (h : i < j) :
    collapse i v j = v j.succ := by
  rw [collapse,Function.update_of_ne (ne_of_gt h),keptWord,dif_neg (ne_of_gt h),keep_succ i j h]

theorem collapse_head (v : Fin (n+2) → A) :
    collapse 0 v =
      (Fin.cons (v 0 * rest v 0) (rest (rest v)) : Fin (n+1) → A) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [collapse,Function.update_self,Fin.cons_zero];rfl
  · rw [collapse_gt _ _ _ (Fin.succ_pos i),Fin.cons_succ];rfl

theorem collapse_tail (i : Fin n) (v : Fin (n+2) → A) :
    collapse i.succ v =
      (Fin.cons (v 0) (collapse i (rest v)) : Fin (n+1) → A) := by
  funext j
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [collapse_lt _ _ _ (Fin.succ_pos i),Fin.cons_zero];rfl
  · rw [Fin.cons_succ]
    rcases lt_trichotomy t i with l|rfl|r
    · rw [collapse_lt _ _ _ (Fin.succ_lt_succ_iff.mpr l),collapse_lt _ _ _ l];rfl
    · rw [collapse,Function.update_self,collapse,Function.update_self];rfl
    · rw [collapse_gt _ _ _ (Fin.succ_lt_succ_iff.mpr r),collapse_gt _ _ _ r];rfl

theorem lead_tail {X : Type} (v : Fin (n+2) → X) :
    lead v = (Fin.cons (v 0) (lead (rest v)) : Fin (n+1) → X) := by
  funext j
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [Fin.cons_zero];rfl
  · rw [Fin.cons_succ];rfl

theorem pre_tail (e : Fin (n+2) → ℤ) (i : Fin n) :
    pre e i.succ = e 0-1 + pre (rest e) i := by
  rw [pre,Fin.sum_univ_succ,if_pos (Fin.succ_pos i)]
  simp only [Fin.succ_lt_succ_iff,pre]
  rfl

theorem merge_form (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (i : Fin n) :
    signedMerge (k:=k) e v i = parity k (pre e i + e i.castSucc - 1) •
      term 1 (collapse i v) 1 := by
  rw [signedMerge,trim_apply]
  rfl

#print axioms collapse_head
#print axioms collapse_tail
#print axioms pre_tail
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
