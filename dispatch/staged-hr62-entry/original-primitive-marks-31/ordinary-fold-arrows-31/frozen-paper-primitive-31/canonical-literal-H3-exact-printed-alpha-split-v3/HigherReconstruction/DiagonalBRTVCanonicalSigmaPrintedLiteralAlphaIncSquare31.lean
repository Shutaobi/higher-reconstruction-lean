import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralAlphaIncArrowRead31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralNativeMatches31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedIncInverseImageSquare31

/-! The actual closed native marks carry the original inclusion to the
image of the fixed, printed coherent α∘i in the actual H3 singularity. -/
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

variable [IsLocalRing R]

theorem canonicalSigmaPrintedLiteralAlphaIncSquare31 :
    canonicalSigmaPrintedIncClass31 A ≫
      Table.degreeZero (canonicalSigmaPrintedLiteralPointMatch31 e nz hEquiv).f =
      Table.degreeZero (canonicalSigmaPrintedLiteralPartMatch31 e nz hEquiv).f ≫
        canonicalSigmaPrintedLiteralAlphaIncArrow31 e nz hEquiv := by
  letI := hEquiv
  have hκ :
      Table.degreeZero (canonicalSigmaPrintedLiteralPointMatch31 e nz hEquiv).f =
        (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom :=
    canonicalSigmaPrintedPointNativeMatch_f31 e nz
  have hₚ :
      Table.degreeZero (canonicalSigmaPrintedLiteralPartMatch31 e nz hEquiv).f =
        (canonicalSigmaPrintedPartInverseImageIso31 e nz).hom :=
    canonicalSigmaPrintedPartNativeMatch_f31 e nz
  have hα := canonicalSigmaPrintedLiteralAlphaIncArrow_read31 e nz hEquiv
  rw [hκ, hₚ, hα]
  exact canonicalSigmaPrintedIncInverseImageSquare31 e nz

#print axioms canonicalSigmaPrintedLiteralAlphaIncSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
