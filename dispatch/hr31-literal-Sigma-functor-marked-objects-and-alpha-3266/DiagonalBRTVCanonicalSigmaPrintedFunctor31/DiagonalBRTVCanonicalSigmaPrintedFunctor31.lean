import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedScope31

/-! The very same literal Σ, specialized to the fixed normalized chart. -/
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
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
abbrev canonicalSigmaPrintedHZeroTarget31 (k R : Type u) [Field k] [CommRing R] [Algebra k R] :=
  Table.OriginalHZeroObj31 (canonicalSigmaPrintedReference31 k R).model.dg

local notation "Cϟ" => (canonicalSigmaPrintedHZeroTarget31 k R)

abbrev canonicalSigmaPrintedFunctor31 (nz : A.potential ≠ 0) : Cₘ ⥤ Cϟ :=
  actualSYReferenceLiteralCokerFunctor31 k (Source.presentation A e) (Source.regular_fibre A nz)

#print axioms canonicalSigmaPrintedFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
