import HigherReconstruction.ContactBarColorEvaluation

/-! Ordered products of actual normalized derivation evaluations on
divided cells, including algebra-valued factors such as u. The signed
multiderivation/first Taylor assembly uses this underlying pairing. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar
open Finset HigherReconstruction.ContactFormal.BarAdjacent

variable {k A C : Type} [Field k] [CharZero k] [Ring A] [Algebra k A]
  [Fintype C] [DecidableEq C]

def orderedCoordinate {n : ℕ} (read : C → Aug k A →ₗ[k] A) (word : Fin n → C) :
    Word k A n →ₗ[k] A :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k n A).compLinearMap
    (fun i => read (word i)))

def diagonalValue {n : ℕ} (v : C → A) (word : Fin n → C) : A :=
  (List.ofFn (v ∘ word)).prod

omit [CharZero k] [Fintype C] in
theorem ordered_letter {n : ℕ} (read : C → Aug k A →ₗ[k] A) (v value : C → A)
    (word labels : Fin n → C)
    (h : ∀ c d, read c (norm (v d)) = if c = d then value c else 0) :
    orderedCoordinate read word (letterTensor (v ∘ labels)) =
      if word = labels then diagonalValue value word else 0 := by
  classical
  rw [orderedCoordinate,letterTensor,PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebraFin_apply]
  simp only [Function.comp_apply,h]
  by_cases e : word = labels
  · subst labels
    simp [diagonalValue,Function.comp_def]
  · rw [if_neg e]
    have no : ∃ j, word j ≠ labels j := by
      by_contra! hi
      exact e (funext hi)
    obtain ⟨j,hj⟩ := no
    apply List.prod_eq_zero
    apply List.mem_ofFn.mpr
    exact ⟨j,if_neg hj⟩

theorem ordered_divided_self {n : ℕ} (read : C → Aug k A →ₗ[k] A) (v value : C → A)
    (word : Fin n → C)
    (h : ∀ c d, read c (norm (v d)) = if c = d then value c else 0) :
    orderedCoordinate read word (divided word v) = diagonalValue value word := by
  classical
  rw [divided_eval]
  simp_rw [ordered_letter read v value word _ h]
  have e (p : Equiv.Perm (Fin n)) :
      (if word = word ∘ p then diagonalValue value word else (0:A)) =
        (if word = word ∘ p then (1:k) else 0) • diagonalValue value word := by
    split <;> simp only [one_smul,zero_smul]
  simp_rw [e]
  rw [← sum_smul,preserving_sum,smul_smul,inv_mul_cancel₀ (divisor_ne_zero _),one_smul]

omit [CharZero k] in
theorem ordered_divided_other {n : ℕ} (read : C → Aug k A →ₗ[k] A) (v value : C → A)
    (word labels : Fin n → C)
    (h : ∀ c d, read c (norm (v d)) = if c = d then value c else 0)
    (no : ∀ p : Equiv.Perm (Fin n), word ≠ labels ∘ p) :
    orderedCoordinate read word (divided labels v) = 0 := by
  classical
  rw [divided_eval]
  simp_rw [ordered_letter read v value word _ h,if_neg (no _)]
  simp

#print axioms ordered_divided_self
#print axioms ordered_divided_other
end HigherReconstruction.ContactFormal.NormalizedBar
