import HigherReconstruction.DiagonalSection31CFOriginalA8AffineRestoreDerivative31
import Mathlib.Topology.Algebra.Module.Determinant

/-! In the actual first-aerial trivialization the group block is the
identity and the native slot block is λI. The determinant is positive
in the actual CF orientation, not the extra quotient density and not
an orientation assumption on arbitrary inward corner charts. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical

variable {b n : ℕ}

theorem cf31A8RestoreAffine_det31 (x : CF31A8AffineFrame b n) :
    (cf31A8RestoreAffineD x).det = x (.inl true) ^ Fintype.card (Slot b n) := by
  let A : Matrix Bool Bool ℝ := 1
  let C : Matrix (Slot b n) Bool ℝ :=
    Matrix.of fun i k => if k then x (.inr i) else cf31A8AffineOffset i
  let D : Matrix (Slot b n) (Slot b n) ℝ :=
    x (.inl true) • (1 : Matrix (Slot b n) (Slot b n) ℝ)
  have hmat : LinearMap.toMatrix' (cf31A8RestoreAffineD x :
      CF31A8AffineFrame b n →ₗ[ℝ] CF31A8AffineFrame b n) = Matrix.fromBlocks A 0 C D := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rcases i with i | i <;> rcases j with j | j
    · simp [A, cf31A8RestoreAffineD, cf31A8AffineProj, Matrix.one_apply]
    · simp [cf31A8RestoreAffineD, cf31A8AffineProj]
    · cases j <;> simp [C, cf31A8RestoreAffineD, cf31A8AffineProj]
    · simp [D, cf31A8RestoreAffineD, cf31A8AffineProj, Matrix.one_apply, smul_eq_mul]
  change LinearMap.det (cf31A8RestoreAffineD x :
      CF31A8AffineFrame b n →ₗ[ℝ] CF31A8AffineFrame b n) = _
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_fromBlocks_zero₁₂]
  simp [A, D, Matrix.det_smul]

theorem cf31A8RestoreAffine_oriented31 (p : CFPositiveAffine31 ℝ) (x : OpenChart ℝ b n) :
    0 < (fderiv ℝ cf31A8RestoreAffineCoordinates (cf31A8AffineInput p x)).det := by
  rw [(cf31A8RestoreAffine_hasFDerivAt31 (cf31A8AffineInput p x)).fderiv, cf31A8RestoreAffine_det31]
  exact pow_pos p.property _

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8RestoreAffine_det31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8RestoreAffine_oriented31
