import HigherReconstruction.ContactBarColorFiber

/-! Actual normalized pure-word coordinates pair to one against the
divided shuffle of the same color word. On distinct permutation
orbits they pair to zero. No restriction to positive arity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar
open Finset HigherReconstruction.ContactFormal.BarAdjacent

variable {k A C : Type} [Field k] [CharZero k] [Ring A] [Algebra k A]
  [Fintype C] [DecidableEq C]

def coordinate {n : ℕ} (read : C → Aug k A →ₗ[k] k) (word : Fin n → C) :
    Word k A n →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
    (fun i => read (word i)))

omit [CharZero k] [Fintype C] in
theorem coordinate_letter {n : ℕ} (read : C → Aug k A →ₗ[k] k) (word : Fin n → C)
    (v : C → A) (labels : Fin n → C)
    (h : ∀ c d, read c (norm (v d)) = if c = d then 1 else 0) :
    coordinate read word (letterTensor (v ∘ labels)) = if word = labels then 1 else 0 := by
  classical
  rw [coordinate,letterTensor,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Function.comp_apply,h]
  by_cases e : word = labels
  · subst labels
    simp
  · rw [if_neg e]
    have no : ∃ j, word j ≠ labels j := by
      by_contra! hi
      exact e (funext hi)
    obtain ⟨j,hj⟩ := no
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [if_neg hj]

omit [CharZero k] in
theorem preserving_sum {n : ℕ} (word : Fin n → C) :
    (∑ p : Equiv.Perm (Fin n), if word = word ∘ p then (1:k) else 0) =
      divisor (k:=k) (countColor word) := by
  classical
  let good : Equiv.Perm (Fin n) → Prop := fun p => ∀ j, word (p j) = word j
  have same (p : Equiv.Perm (Fin n)) : (word = word ∘ p) ↔ good p :=
    ⟨fun e j => (congrFun e j).symm,fun e => (funext e).symm⟩
  have cardEq : (univ.filter good).card = Fintype.card (Preserving word) := by
    exact (Fintype.card_of_subtype (univ.filter good)
      (fun _ => by simp only [mem_filter,mem_univ,true_and,good]) :
        Fintype.card (Preserving word) = (univ.filter good).card).symm
  have sums : (∑ p : Equiv.Perm (Fin n), if word = word ∘ p then (1:k) else 0) =
      ∑ p : Equiv.Perm (Fin n), if good p then (1:k) else 0 := by
    apply sum_congr rfl
    intro p _
    by_cases h : good p
    · rw [if_pos h,if_pos ((same p).mpr h)]
    · rw [if_neg h,if_neg (fun e => h ((same p).mp e))]
  calc
    _ = ∑ p : Equiv.Perm (Fin n), if good p then (1:k) else 0 := sums
    _ = ∑ _p ∈ (univ.filter good), (1:k) :=
      (Finset.sum_filter (s:=univ) good (fun _ => (1:k))).symm
    _ = ((univ.filter good).card : k) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ = (Fintype.card (Preserving word) : k) := congrArg (fun x : ℕ => (x:k)) cardEq
    _ = (↑((∏ c : C, (countColor word c).factorial) : ℕ) : k) := by
      exact congrArg (fun x : ℕ => (x:k)) (preserving_card word)
    _ = divisor (k:=k) (countColor word) := Nat.cast_prod (fun c : C => (countColor word c).factorial) univ

theorem coordinate_divided_self {n : ℕ} (read : C → Aug k A →ₗ[k] k)
    (v : C → A) (word : Fin n → C)
    (h : ∀ c d, read c (norm (v d)) = if c = d then 1 else 0) :
    coordinate read word (divided word v) = 1 := by
  classical
  rw [divided_eval]
  simp_rw [coordinate_letter read word v _ h]
  rw [preserving_sum,smul_eq_mul, inv_mul_cancel₀ (divisor_ne_zero _)]

omit [CharZero k] in
theorem coordinate_divided_other {n : ℕ} (read : C → Aug k A →ₗ[k] k)
    (v : C → A) (word labels : Fin n → C)
    (h : ∀ c d, read c (norm (v d)) = if c = d then 1 else 0)
    (not_perm : ∀ σ : Equiv.Perm (Fin n), word ≠ labels ∘ σ) :
    coordinate read word (divided labels v) = 0 := by
  classical
  rw [divided_eval]
  simp_rw [coordinate_letter read word v _ h, if_neg (not_perm _)]
  simp

#print axioms coordinate_letter
#print axioms preserving_sum
#print axioms coordinate_divided_self
#print axioms coordinate_divided_other
end HigherReconstruction.ContactFormal.NormalizedBar
