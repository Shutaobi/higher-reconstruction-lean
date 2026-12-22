import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31

/-! Preserve the exact published α∘i in the *reference* ordinary
projection before applying any inverse equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

variable [IsLocalRing R]

theorem canonicalSigmaPrintedSelectedAlphaRefRead31 :
    (canonicalSigmaPrintedProjection31 k R).map (canonicalSigmaPrintedSelectedAlphaArrow31 e) =
      canonicalPrintedP0IntoResidue31 e nz :=
  (canonicalSigmaPrintedProjection_map_rewrap31 (k:=k) (canonicalSigmaPrintedSelectedAlphaArrow31 e)).trans
    (canonicalPrintedP0IntoResidue_read31 e nz).symm

#print axioms canonicalSigmaPrintedSelectedAlphaRefRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
