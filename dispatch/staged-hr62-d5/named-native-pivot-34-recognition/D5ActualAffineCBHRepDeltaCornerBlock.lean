import D5ActualAffineCBHDeltaMatrixProjectors

/-! The extending block is genuinely rank one. Its (0,0) entry is
multiplicative on matrices supported on that same block, not on
the full matrix ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u v
variable {R : Type u} [CommRing R]

theorem extendingMatrix_single (M : Mat R) (hL : E R none * M = M) (hR : M * E R none = M) :
    M = Matrix.single 0 0 (M 0 0) := by
  calc
    M = E R none * M * E R none := by rw [hL, hR]
    _ = Matrix.single 0 0 (M 0 0) := by
      change (Matrix.single 0 0 (1 : R) * M * Matrix.single 0 0 (1 : R) : Mat R) = _
      rw [Matrix.single_mul_mul_single, one_mul, mul_one]

theorem extendingMatrix_entry_mul {M : Mat R} (N : Mat R)
    (hL : E R none * M = M) (hR : M * E R none = M) :
    (M * N : Mat R) 0 0 = M 0 0 * N 0 0 := by
  calc
    _ = (Matrix.single 0 0 (M 0 0) * N : Mat R) 0 0 :=
      congrArg (fun P : Mat R => (P * N : Mat R) 0 0) (extendingMatrix_single M hL hR)
    _ = _ := Matrix.single_mul_apply_same (M 0 0) 0 0 0 N

theorem extendingMatrix_scalar_entry {S : Type v} [CommRing S] [Algebra R S] (r : R) :
    (algebraMap R (Mat S) r * E S none : Mat S) 0 0 = algebraMap R S r := by
  change (algebraMap R (Mat S) r * Matrix.single 0 0 (1 : S) : Mat S) 0 0 = _
  simp [Matrix.algebraMap_matrix_apply]

#print axioms extendingMatrix_single
#print axioms extendingMatrix_entry_mul
#print axioms extendingMatrix_scalar_entry
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
