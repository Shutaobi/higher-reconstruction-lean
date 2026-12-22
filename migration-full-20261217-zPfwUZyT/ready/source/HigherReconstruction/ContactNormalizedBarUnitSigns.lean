import HigherReconstruction.ContactNormalizedBarUnit

/-! The two signed merges touching an interior unit cancel, and the single
merge touching an endpoint unit cancels its outer face. These are equalities
in the actual normalized outer tensor of the shortened word. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open Finset HigherReconstruction.ContactFormal.OddLaurent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def pre {n : ℕ} (d : Fin (n+1) → ℤ) (i : Fin n) : ℤ :=
  ∑ j : Fin n, if j < i then d j.castSucc - 1 else 0

theorem prefix_val {n : ℕ} (d : Fin (n+1) → ℤ) (i : Fin n) :
    prefixDegree i d Subtype.val = pre d i := by
  apply sum_congr rfl
  intro j _
  by_cases h : j < i
  · have h' : j.val < i.val := h
    rw [dif_pos h',if_pos h,keep_cast i j h]
  · have h' : ¬j.val < i.val := h
    rw [dif_neg h',if_neg h]

theorem pre_step {n : ℕ} (d : Fin (n+2) → ℤ) (i : Fin n) :
    pre d i.succ = pre d i.castSucc + d i.castSucc.castSucc - 1 := by
  rw [pre,pre]
  rw [show (∑ j : Fin (n+1), if j < i.succ then d j.castSucc - 1 else 0) =
      ∑ j : Fin (n+1), ((if j < i.castSucc then d j.castSucc - 1 else 0) +
        (if j = i.castSucc then d i.castSucc.castSucc - 1 else 0)) by
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy j i.castSucc with l | rfl | r
    · have h : j < i.succ := lt_trans l (by change i.val < i.val+1; omega)
      simp [h,l,ne_of_lt l]
    · have h : i.castSucc < i.succ := by change i.val < i.val+1; omega
      simp [h]
    · have h : i.succ ≤ j := by
        change i.val < j.val at r
        change i.val+1 ≤ j.val
        omega
      simp [not_lt_of_ge h, not_lt_of_ge r.le, ne_of_gt r]]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  ring

def signedMerge {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (i : Fin n) :
    Outer k A n :=
  parity k (pre d i + d i.castSucc - 1) • trim i v Subtype.val (v i.castSucc * v i.succ)

theorem unit_middle {n : ℕ} (d : Fin (n+2) → ℤ) (v : Fin (n+2) → A) (i : Fin n)
    (hv : v i.castSucc.succ = 1) (hd : d i.castSucc.succ = 0) :
    signedMerge (k:=k) d v i.castSucc + signedMerge d v i.succ = 0 := by
  have e : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  rw [signedMerge,signedMerge,trim_unit_right _ _ hv,trim_unit_left _ _ (e.symm ▸ hv),
    pre_step,e,hd]
  have p : parity k (pre d i.castSucc + d i.castSucc.castSucc - 1 + 0 - 1) =
      -parity k (pre d i.castSucc + d i.castSucc.castSucc - 1) := by
    have h (z : ℤ) : z + 0 - 1 = z + (-1) := by ring
    rw [h,HigherReconstruction.ContactFormal.BarAdjacent.parity_add]
    norm_num [parity]
  rw [p,← add_smul,add_neg_cancel,zero_smul]

def leftEnd {n : ℕ} (v : Fin (n+1) → A) : Outer k A n :=
  outer (v 0) (letterTensor (deleteLetter v 0)) 1

def rightEnd {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) : Outer k A n :=
  parity k ((d (Fin.last n)-1) * (∑ j : Fin n, (d j.castSucc - 1))) •
    outer 1 (letterTensor (deleteLetter v (Fin.last n))) (v (Fin.last n))

theorem unit_start {n : ℕ} (d : Fin (n+2) → ℤ) (v : Fin (n+2) → A)
    (hv : v 0 = 1) (hd : d 0 = 0) : signedMerge (k:=k) d v 0 + leftEnd v = 0 := by
  have e : (0 : Fin (n+1)).castSucc = 0 := rfl
  rw [signedMerge,trim_unit_left _ _ (e.symm ▸ hv),e,leftEnd,hv,hd]
  have h : pre d 0 = 0 := by simp [pre]
  rw [h]
  have p : parity k (0 + 0 - 1) = -1 := by norm_num [parity]
  rw [p]
  let z : Outer k A (n+1) := outer 1 (letterTensor (deleteLetter v 0)) 1
  change (-1:k) • z + z = 0
  calc
    (-1:k) • z + z = ((-1:k) + 1) • z := by rw [add_smul,one_smul]
    _ = 0 := by simp

theorem pre_last {n : ℕ} (d : Fin (n+2) → ℤ) :
    pre d (Fin.last n) + d (Fin.last n).castSucc - 1 =
      ∑ j : Fin (n+1), (d j.castSucc - 1) := by
  have h : (∑ j : Fin (n+1), (d j.castSucc - 1)) =
      ∑ j : Fin (n+1), ((if j < Fin.last n then d j.castSucc - 1 else 0) +
        (if j = Fin.last n then d (Fin.last n).castSucc - 1 else 0)) := by
    apply sum_congr rfl
    intro j _
    by_cases e : j = Fin.last n
    · simp [e]
    · have l : j < Fin.last n := by
        have ne : j.val ≠ n := fun h => e (Fin.ext h)
        change j.val < n
        omega
      simp [l,e]
  rw [h,sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  unfold pre
  ring

theorem unit_finish {n : ℕ} (d : Fin (n+2) → ℤ) (v : Fin (n+2) → A)
    (hv : v (Fin.last (n+1)) = 1) (hd : d (Fin.last (n+1)) = 0) :
    signedMerge (k:=k) d v (Fin.last n) = rightEnd d v := by
  have e : (Fin.last n).succ = Fin.last (n+1) := rfl
  rw [signedMerge,trim_unit_right _ _ (e.symm ▸ hv),e,rightEnd,pre_last,hv,hd]
  simp only [zero_sub,one_mul,neg_mul]
  have p (z : ℤ) : parity k z = parity k (-z) := by
    simp only [parity,zpow_neg,← inv_zpow,inv_neg,inv_one]
  rw [← p]

#print axioms prefix_val
#print axioms pre_step
#print axioms unit_middle
#print axioms unit_start
#print axioms pre_last
#print axioms unit_finish
end HigherReconstruction.ContactFormal.NormalizedBar
