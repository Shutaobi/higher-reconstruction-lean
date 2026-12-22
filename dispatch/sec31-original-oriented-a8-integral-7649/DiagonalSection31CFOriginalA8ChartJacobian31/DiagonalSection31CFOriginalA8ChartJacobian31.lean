import HigherReconstruction.DiagonalSection31CFNormalizedA8WedgeEval31
import Mathlib.Topology.Algebra.Module.Determinant

/-! The compact chart is read in the original printed slot order, so
the derivative columns are indexed by the same slots as the frozen
angle covectors. This is the signed Jacobian, with no unit assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical

variable {b n : ℕ}

theorem cf31NormalizedA8Wedge_derivativeFrame31 (G : Graph b n)
    (x : Chart ℝ b n) (A : Chart ℝ b n →L[ℝ] Chart ℝ b n) :
    cf31NormalizedA8WedgeEval G x (fun j => A (Pi.single j 1)) =
      cf31AmbientNormalizedA8 G x * A.det := by
  rw [cf31NormalizedA8WedgeEval_eq]
  have e : (Matrix.of (fun j : Slot b n => A (Pi.single j 1)) :
        Matrix (Slot b n) (Slot b n) ℝ) =
      (LinearMap.toMatrix' (A : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n)).transpose := by
    ext i j
    rfl
  rw [e, Matrix.det_transpose, LinearMap.det_toMatrix']

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31NormalizedA8Wedge_derivativeFrame31
