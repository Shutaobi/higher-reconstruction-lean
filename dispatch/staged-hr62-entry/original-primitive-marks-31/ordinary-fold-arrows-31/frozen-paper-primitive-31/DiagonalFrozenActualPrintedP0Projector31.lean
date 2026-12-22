import HigherReconstruction.DiagonalFrozenActualPrintedP0Split31

/-! The strict split's actual projector is the original literal product,
by the checked abstract formula and the prior all-false piece's value. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {T : Finset I}
namespace Axis.Hyper.Blocks
open DiagonalPowerBoxes PointRecovery ExteriorCoordinates
open Characteristic.Corner
variable {y w : J → I} (B : Blocks T b y w)
variable [Fintype J] (hb : Splits F b)
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 55000
theorem frozenP0Split_projector31 :
    (B.frozenP0Split31 hb).proj.val = B.project (fun _ => false) :=
  (@Upper.Piece.shiftRetract_projectorVal31 (R k I) _ (curvature F) (point hb)
    (B.primitive hb) (B.frozenP0Piece31 hb)).trans (B.frozenP0Piece_projector31 hb)

#print axioms frozenP0Split_projector31
end Axis.Hyper.Blocks
end HigherReconstruction.Characteristic.K
end
