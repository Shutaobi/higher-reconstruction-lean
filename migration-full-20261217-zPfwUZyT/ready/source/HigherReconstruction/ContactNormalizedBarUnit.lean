import HigherReconstruction.ContactNormalizedBarFaces

/-! Unit deletion identities for actual normalized tensors, at either side of
an adjacent merge.  Unit entries not touched by the merge still annihilate the
tensor. These statements concern the full homogeneous A-word before quotienting. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open HigherReconstruction.ContactFormal.BarAdjacent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def deleteLetter {n : ℕ} (v : Fin (n+1) → A) (p : Fin (n+1)) : Fin n → A :=
  v ∘ p.succAbove

theorem keep_cast {n : ℕ} (i j : Fin n) (h : j < i) :
    (keep i j (ne_of_lt h)).val = j.castSucc := by
  apply Fin.ext
  change (if j.val < i.val then j.val else j.val+1) = j.val
  exact if_pos h

theorem keep_succ {n : ℕ} (i j : Fin n) (h : i < j) :
    (keep i j (ne_of_gt h)).val = j.succ := by
  apply Fin.ext
  change (if j.val < i.val then j.val else j.val+1) = j.val+1
  exact if_neg (not_lt_of_ge h.le)

theorem update_unit_left {n : ℕ} (i : Fin n) (v : Fin (n+1) → A)
    (h : v i.castSucc = 1) :
    Function.update (keptWord i v Subtype.val) i (v i.castSucc * v i.succ) =
      deleteLetter v i.castSucc := by
  funext j
  rcases lt_trichotomy j i with l | rfl | r
  · rw [Function.update_of_ne (ne_of_lt l),keptWord,dif_neg (ne_of_lt l)]
    simp only [keep_cast i j l, deleteLetter,Function.comp_apply,Fin.succAbove_castSucc_of_lt _ _ l]
  · simp [h,deleteLetter]
  · rw [Function.update_of_ne (ne_of_gt r),keptWord,dif_neg (ne_of_gt r)]
    simp only [keep_succ i j r, deleteLetter,Function.comp_apply,Fin.succAbove_castSucc_of_le _ _ r.le]

theorem update_unit_right {n : ℕ} (i : Fin n) (v : Fin (n+1) → A)
    (h : v i.succ = 1) :
    Function.update (keptWord i v Subtype.val) i (v i.castSucc * v i.succ) =
      deleteLetter v i.succ := by
  funext j
  rcases lt_trichotomy j i with l | rfl | r
  · rw [Function.update_of_ne (ne_of_lt l),keptWord,dif_neg (ne_of_lt l)]
    simp only [keep_cast i j l, deleteLetter,Function.comp_apply,Fin.succAbove_succ_of_le _ _ l.le]
  · simp [h,deleteLetter]
  · rw [Function.update_of_ne (ne_of_gt r),keptWord,dif_neg (ne_of_gt r)]
    simp only [keep_succ i j r, deleteLetter,Function.comp_apply,Fin.succAbove_succ_of_lt _ _ r]

theorem trim_unit_left {n : ℕ} (i : Fin n) (v : Fin (n+1) → A) (h : v i.castSucc = 1) :
    trim (k:=k) i v Subtype.val (v i.castSucc * v i.succ) =
      outer 1 (letterTensor (deleteLetter v i.castSucc)) 1 := by
  rw [trim_apply,update_unit_left i v h]

theorem trim_unit_right {n : ℕ} (i : Fin n) (v : Fin (n+1) → A) (h : v i.succ = 1) :
    trim (k:=k) i v Subtype.val (v i.castSucc * v i.succ) =
      outer 1 (letterTensor (deleteLetter v i.succ)) 1 := by
  rw [trim_apply,update_unit_right i v h]

theorem trim_untouched {n : ℕ} (i j : Fin n) (h : j ≠ i) (v : Fin (n+1) → A)
    (h₁ : v (keep i j h).val = 1) (a : A) : trim (k:=k) i v Subtype.val a = 0 := by
  rw [trim_apply,unit_slot_zero _ j,← outerSlot_apply,map_zero]
  simpa only [Function.update_of_ne h, keptWord, dif_neg h] using h₁

#print axioms trim_unit_left
#print axioms trim_unit_right
#print axioms trim_untouched
end HigherReconstruction.ContactFormal.NormalizedBar
