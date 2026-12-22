import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaIncComposite31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedPVAlphaInc31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31

/-! The same selected printed alpha∘i in the actual quotient, after
the literal Σ coordinates of its original source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
variable [IsLocalRing R]
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
local notation "Cϟ" => (canonicalSigmaPrintedHZeroTarget31 k R)
local notation "qϟ" => (canonicalSigmaPrintedProjection31 k R)


theorem canonicalSigmaPrintedAlphaInc31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedAlphaIncComposite31 e nz = canonicalPrintedP0IntoResidue31 e nz :=
  (canonicalSigmaPrintedAlphaIncComposite_coker31 e nz).trans
    ((canonicalPrintedPVAlphaInc31 e).trans (canonicalPrintedP0IntoResidue_read31 e nz).symm)

#print axioms canonicalSigmaPrintedAlphaInc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
