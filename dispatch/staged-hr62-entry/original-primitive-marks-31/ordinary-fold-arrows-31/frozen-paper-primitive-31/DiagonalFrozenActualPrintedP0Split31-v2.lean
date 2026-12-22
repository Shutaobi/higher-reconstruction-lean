import HigherReconstruction.DiagonalUpperPieceShiftRetract31
import HigherReconstruction.HHBarCharHyperPiece

/-! The actual printed p₀K is a literal cohomological shift of the fixed
all-E₂₂ image probe: regrade the two closed homogeneous matrix-link maps
to degree zero.  The two maps split strictly, with projector the printed
product of all E₁₁ and not the vacuum projector. -/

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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000

abbrev frozenP0Piece31 : Upper.Piece (point hb) (B.primitive hb) :=
  B.piece hb (fun _ => false)

abbrev frozenP0Object31 : Probe (R k I) (curvature F) :=
  (B.primitive hb).shift (B.frozenP0Piece31 hb).n

def frozenP0Split31 : Upper.Retract (B.frozenP0Object31 hb) (point hb) :=
  (B.frozenP0Piece31 hb).shiftRetract31

theorem frozenP0Split_projector31 :
    (B.frozenP0Split31 hb).proj.val = B.project (fun _ => false) :=
  ((B.frozenP0Piece31 hb).shiftRetract_projectorVal31).trans
    (B.piece_proj hb (fun _ => false))

#print axioms frozenP0Split31
#print axioms frozenP0Split_projector31
end Axis.Hyper.Blocks
end HigherReconstruction.Characteristic.K
end
