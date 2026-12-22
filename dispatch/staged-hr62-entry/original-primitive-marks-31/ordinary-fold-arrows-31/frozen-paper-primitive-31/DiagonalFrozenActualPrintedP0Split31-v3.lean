import HigherReconstruction.DiagonalFrozenPrintedP0PieceData31
import HigherReconstruction.DiagonalUpperPieceShiftRetract31

/-! Specialize the checked abstract retract using opaque piece data.
The projector-identification proof is intentionally in a later leaf. -/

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
abbrev frozenP0Object31 : Probe (R k I) (curvature F) :=
  (B.primitive hb).shift (B.frozenP0Piece31 hb).n

#print axioms frozenP0Object31

def frozenP0Split31 : Upper.Retract (B.frozenP0Object31 hb) (point hb) :=
  @Upper.Piece.shiftRetract31 (R k I) _ (curvature F) (point hb) (B.primitive hb)
    (B.frozenP0Piece31 hb)

#print axioms frozenP0Split31
end Axis.Hyper.Blocks
end HigherReconstruction.Characteristic.K
end
