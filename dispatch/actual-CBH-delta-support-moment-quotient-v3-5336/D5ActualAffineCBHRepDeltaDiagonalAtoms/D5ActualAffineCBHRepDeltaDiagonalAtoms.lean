import D5ActualAffineCBHRepDeltaSlots

/-! A once-only pure coordinate table and two generic diagonal
identities. No finite matrix simplifier is run over 48 large goals. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

theorem rowVertex_none (i : Fin 8) : rowVertex i = none ↔ i = 0 := by
  fin_cases i <;> decide

theorem rowVertex_some0 (i : Fin 8) : rowVertex i = some 0 ↔ i = 1 := by
  fin_cases i <;> decide

theorem rowVertex_some1 (i : Fin 8) : rowVertex i = some 1 ↔ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

theorem rowVertex_some2 (i : Fin 8) : rowVertex i = some 2 ↔ i = 4 ∨ i = 5 := by
  fin_cases i <;> decide

theorem rowVertex_some3 (i : Fin 8) : rowVertex i = some 3 ↔ i = 6 := by
  fin_cases i <;> decide

theorem rowVertex_some4 (i : Fin 8) : rowVertex i = some 4 ↔ i = 7 := by
  fin_cases i <;> decide

universe u
variable (R : Type u) [CommRing R]

theorem single_eq_delta_diagonal (k : Fin 8) :
    (Matrix.single k k (1 : R) : Mat R) = Matrix.diagonal (fun i => if i = k then (1 : R) else 0) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hk : i = k
    · subst i
      exact (Matrix.single_apply_same k k (1 : R)).trans (if_pos rfl).symm
    · exact (Matrix.single_apply_of_row_ne (fun h => hk h.symm) k i (1 : R)).trans (if_neg hk).symm
  · rw [Matrix.single_apply_of_ne k k (1 : R) i j (fun h => hij (h.1.symm.trans h.2)),
        Matrix.diagonal_apply_ne _ hij]

theorem pair_eq_delta_diagonal (k l : Fin 8) (hkl : k ≠ l) :
    (Matrix.single k k (1 : R) + Matrix.single l l (1 : R) : Mat R) =
      Matrix.diagonal (fun i => if i = k ∨ i = l then (1 : R) else 0) := by
  rw [single_eq_delta_diagonal R k, single_eq_delta_diagonal R l, Matrix.diagonal_add]
  apply congrArg (Matrix.diagonal : (Fin 8 → R) → Mat R)
  funext i
  change (if i = k then (1 : R) else 0) + (if i = l then (1 : R) else 0) = _
  by_cases hk : i = k
  · have hl : i ≠ l := fun h => hkl (hk.symm.trans h)
    rw [if_pos hk, if_neg hl, if_pos (Or.inl hk), add_zero]
  · by_cases hl : i = l
    · rw [if_neg hk, if_pos hl, if_pos (Or.inr hl), zero_add]
    · have hbad : ¬(i = k ∨ i = l) := fun h => Or.elim h hk hl
      rw [if_neg hk, if_neg hl, if_neg hbad, add_zero]

#print axioms rowVertex_none
#print axioms rowVertex_some0
#print axioms rowVertex_some1
#print axioms rowVertex_some2
#print axioms rowVertex_some3
#print axioms rowVertex_some4
#print axioms single_eq_delta_diagonal
#print axioms pair_eq_delta_diagonal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
