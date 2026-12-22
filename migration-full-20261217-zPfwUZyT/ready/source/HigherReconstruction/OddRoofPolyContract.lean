import HigherReconstruction.OddRoofPolyBlade
import HigherReconstruction.OddRoofPolyCross
/-! Exact removal signs and anticommutation of contractions on
the ordered exterior coordinates. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] (z : Labels I)
  {i j : Option I} {a : Finset (Option I)}

theorem contracted (i : Option I) (p : Poly k I) (a : Finset (Option I)) :
    contractL z i p a = if i ∈ a then 0 else
    (-1:La k I)^belowCount z i a * p (insert i a) := rfl

theorem absent (h : i ∉ a) (x : La k I) : contractL z i (blade a x) = 0 := by
  funext s
  have hn : a ≠ insert i s := fun e => h (e.symm ▸ mem_insert_self i s)
  rw [contracted,blade,if_neg hn,mul_zero,ite_self]
  rfl

theorem inserted (h : i ∉ a) (x : La k I) :
    contractL z i (blade (insert i a) x) =
      blade a ((-1:La k I)^belowCount z i a * x) := by
  funext s
  rw [contracted]
  by_cases he : a = s
  · subst s
    rw [if_neg h,blade_at,blade_at]
  rw [show blade a ((-1:La k I)^belowCount z i a * x) s = 0 from if_neg he]
  by_cases hs : i ∈ s
  · exact if_pos hs
  have hn : insert i a ≠ insert i s := by
    intro e
    have u := congrArg (fun b : Finset (Option I) => b.erase i) e
    dsimp only at u
    rw [erase_insert h,erase_insert hs] at u
    exact he u
  rw [if_neg hs,blade,if_neg hn,mul_zero]

theorem contract_square (i : Option I) (p : Poly k I) :
    contractL z i (contractL z i p) = 0 := by
  funext s
  rw [contracted,contracted,if_pos (mem_insert_self _ _),mul_zero,ite_self]
  rfl

theorem odd_swapped {R : Type*} [Ring R] {a b t d : ℕ} (h : a+t=b+d+1 ∨ b+d=a+t+1)
    (x : R) : (-1:R)^a*((-1:R)^t*x) = -((-1:R)^b*((-1:R)^d*x)) := by
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  rcases h with h|h
  · rw [h,pow_succ',mul_assoc,neg_one_mul]
  · rw [h,pow_succ',mul_assoc,neg_one_mul,neg_neg]

theorem contract_anticommute (i j : Option I) (p : Poly k I) :
    contractL z i (contractL z j p) = -(contractL z j (contractL z i p)) := by
  by_cases h : j = i
  · subst j
    rw [contract_square,neg_zero]
  funext s
  by_cases hi : i ∈ s
  · simp [contracted,hi]
  by_cases hj : j ∈ s
  · simp [contracted,hj]
  rw [Pi.neg_apply,contracted,if_neg hi,contracted,if_neg (by simp [h,hj]),
    contracted,if_neg hj,contracted,if_neg (by simp [Ne.symm h,hi]),insert_comm j i]
  apply odd_swapped
  rw [below_insert z j hi,below_insert z i hj]
  have ne : z i ≠ z j := fun q => h (z.injective q).symm
  split <;> split <;> omega

#print axioms absent
#print axioms inserted
#print axioms contract_square
#print axioms odd_swapped
#print axioms contract_anticommute
end HigherReconstruction.OddRoof.DiscChart.Weight
