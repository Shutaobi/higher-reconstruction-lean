import D5ActualAffineCBHRepDeltaSlots

/-! The slot labeling is the same block decomposition as in the
checked size-eight δ model. No extra matrix variables are hidden
by an isomorphism of indexing types. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u
variable (R : Type u) [CommRing R]

theorem E_eq_blockDiagonal (v : Option V) :
    E R v = Matrix.diagonal (fun i => if rowVertex i = v then (1 : R) else 0) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    rcases v with _ | v
    · fin_cases i <;> simp (config := {decide := true}) [E, rowVertex, Matrix.single]
    · fin_cases v <;> fin_cases i <;> simp (config := {decide := true}) [E, rowVertex, Matrix.single]
  · have hs (k : Fin 8) : Matrix.single k k (1 : R) i j = 0 :=
      Matrix.single_apply_of_ne k k (1 : R) i j (fun hh => h (hh.1.symm.trans hh.2))
    rw [Matrix.diagonal_apply_ne _ h]
    rcases v with _ | v
    · simp [E, hs]
    · fin_cases v <;> simp [E, hs]

theorem rawArrow_source (a : Arrow) : E (Polynomial R) a.sourceVertex * rawArrow R a = rawArrow R a := by
  rw [E_eq_blockDiagonal]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul]
  by_cases hi : rowVertex i = a.sourceVertex
  · rw [if_pos hi, one_mul]
  · rw [if_neg hi, zero_mul, rawArrow_entry_of_invalid R a i j (fun h => hi h.1)]

theorem rawArrow_target (a : Arrow) : rawArrow R a * E (Polynomial R) a.targetVertex = rawArrow R a := by
  rw [E_eq_blockDiagonal]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  by_cases hj : rowVertex j = a.targetVertex
  · rw [if_pos hj, mul_one]
  · rw [if_neg hj, mul_zero, rawArrow_entry_of_invalid R a i j (fun h => hj h.2)]

#print axioms E_eq_blockDiagonal
#print axioms rawArrow_source
#print axioms rawArrow_target
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
