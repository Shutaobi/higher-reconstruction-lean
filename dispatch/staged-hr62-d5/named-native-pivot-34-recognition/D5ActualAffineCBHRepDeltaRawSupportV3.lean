import D5ActualAffineCBHRepDeltaDiagonalAtoms

/-! The slot labeling is the same block decomposition as in the
checked size-eight δ model. No extra matrix variables are hidden
by an isomorphism of indexing types. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u
variable (R : Type u) [CommRing R]

theorem E_eq_blockDiagonal (v : Option V) :
    E R v = Matrix.diagonal (fun i => if rowVertex i = v then (1 : R) else 0)  := by
  rcases v with _ | v
  · simpa only [rowVertex_none] using single_eq_delta_diagonal R 0
  · fin_cases v
    · change (Matrix.single 1 1 (1 : R) : Mat R) =
        Matrix.diagonal (fun i => if rowVertex i = some 0 then (1 : R) else 0)
      simpa only [rowVertex_some0] using single_eq_delta_diagonal R 1
    · change (Matrix.single 2 2 (1 : R) + Matrix.single 3 3 (1 : R) : Mat R) =
        Matrix.diagonal (fun i => if rowVertex i = some 1 then (1 : R) else 0)
      simpa only [rowVertex_some1] using pair_eq_delta_diagonal R 2 3 (by decide)
    · change (Matrix.single 4 4 (1 : R) + Matrix.single 5 5 (1 : R) : Mat R) =
        Matrix.diagonal (fun i => if rowVertex i = some 2 then (1 : R) else 0)
      simpa only [rowVertex_some2] using pair_eq_delta_diagonal R 4 5 (by decide)
    · change (Matrix.single 6 6 (1 : R) : Mat R) =
        Matrix.diagonal (fun i => if rowVertex i = some 3 then (1 : R) else 0)
      simpa only [rowVertex_some3] using single_eq_delta_diagonal R 6
    · change (Matrix.single 7 7 (1 : R) : Mat R) =
        Matrix.diagonal (fun i => if rowVertex i = some 4 then (1 : R) else 0)
      simpa only [rowVertex_some4] using single_eq_delta_diagonal R 7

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
