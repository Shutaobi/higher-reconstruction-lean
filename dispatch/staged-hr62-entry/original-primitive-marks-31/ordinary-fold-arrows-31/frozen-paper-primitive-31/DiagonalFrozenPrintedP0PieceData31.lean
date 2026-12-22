import HigherReconstruction.HHBarCharHyperPiece

/-! Only the all-false graded piece, and its previously proved exact
all-E₁₁ projector. No shift or coker elaboration. -/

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
def frozenP0Piece31 : Upper.Piece (point hb) (B.primitive hb) :=
  B.piece hb (fun _ => false)

#print axioms frozenP0Piece31

theorem frozenP0Piece_projector31 :
    (B.frozenP0Piece31 hb).projector.val = B.project (fun _ => false) :=
  B.piece_proj hb (fun _ => false)

#print axioms frozenP0Piece_projector31
end Axis.Hyper.Blocks
end HigherReconstruction.Characteristic.K
end
