import HigherReconstruction.DiagonalBRTVActualLiteralCanonicalProjection31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInverseImage31

/-! Read the actual H3 singularity projection on the same normalized chart.
The target label is definitionally the object of the original audited
inverse Σ, not a second equivalence supplied by an existence claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
set_option maxRecDepth 4700

abbrev canonicalSigmaPrintedLiteralSingularity31 : Singularity k R :=
  actualLiteralCanonicalSingularity31 k (Source.presentation A e)
    (Source.regular_fibre A nz) hEquiv

theorem canonicalSigmaPrintedLiteralAtModule31 (M : Coh R) :
    (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.atModule M =
      (letI := hEquiv
       (canonicalSigmaPrintedEquivalence31 e nz).inverse.obj
         ((canonicalSigmaPrintedProjection31 k R).obj ⟨M⟩)).val := by
  rfl

#print axioms canonicalSigmaPrintedLiteralSingularity31
#print axioms canonicalSigmaPrintedLiteralAtModule31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
