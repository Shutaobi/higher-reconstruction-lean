import HigherReconstruction.ContactHKRCorrectedBoundary

/-! In each comparison cell the right-axis sign is exactly the sign
from its remaining period letter. In particular deleting an exterior
letter after the unique period changes the right action sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.OddLaurent

variable {k I : Type} [Field k] [DecidableEq I]

theorem axis_suspended (c : Option I) : axisDegree c - 1 = if c = none then 1 else 0 := by
  cases c <;> simp [axisDegree]

theorem axis_sum_period {n : ℕ} (word : Fin n → Option I) :
    (∑ i : Fin n, (axisDegree (word i)-1)) = (countColor word none : ℤ) := by
  simp only [axis_suspended]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem axis_prefix_delete {n : ℕ} (word : Fin (n+1) → Option I) (p : Fin (n+1)) :
    prefixWeight (k:=k) word axisDegree (word p) =
      parity k (countColor (deleteFirst word p) none : ℤ) := by
  have H := congrFun (HigherReconstruction.ContactFormal.NormalizedBar.count_delete word p) none
  rw [prefixWeight,axis_sum_period,axis_suspended]
  by_cases hp : word p = none
  · have hn : 0 < countColor word none := Finset.card_pos.mpr
      ⟨p,mem_filter.mpr ⟨mem_univ p,hp⟩⟩
    rw [hp,Function.update_self] at H
    rw [hp,if_pos rfl,H,Nat.cast_sub (Nat.succ_le_iff.mpr hn),Nat.cast_one]
  · rw [if_neg hp,sub_zero]
    rw [Function.update_of_ne (Ne.symm hp)] at H
    rw [H]

#print axioms axis_prefix_delete
end HigherReconstruction.ContactFormal.HKR
