import HigherReconstruction.DiagonalFrozenPrintedPrimitive31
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

def frozenP0Split31 : Upper.Retract (B.frozenP0Object31 hb) (point hb) where
  inn := Upper.away (add_neg_cancel (B.frozenP0Piece31 hb).n) (B.frozenP0Piece31 hb).y
  out := Upper.toward (B.frozenP0Piece31 hb).x
  di := Upper.away_d (add_neg_cancel (B.frozenP0Piece31 hb).n)
    (B.frozenP0Piece31 hb).y (B.frozenP0Piece31 hb).dy
  do' := Upper.toward_d (B.frozenP0Piece31 hb).x (B.frozenP0Piece31 hb).dx
  back := by
    apply Subtype.ext
    exact congrArg Subtype.val (B.frozenP0Piece31 hb).back

theorem frozenP0Split_projector31 :
    (B.frozenP0Split31 hb).proj.val = B.project (fun _ => false) := by
  change (B.frozenP0Piece31 hb).projector.val = B.project (fun _ => false)
  exact B.piece_proj hb (fun _ => false)

variable [CharZero k] (ad : Adapted T b)

def frozenP0ActualEndIso31 :
    Iso (Upper.Endk (algebraMap k (R k I)) (B.frozenP0Object31 hb)) (B.frozenP031 ad).algebra :=
  (B.frozenP0Split31 hb).realize (Differential.ordinaryIso hb) (B.frozenP031 ad)
    (Subtype.ext ((B.frozenP0_value31 ad).trans (B.frozenP0Split_projector31 hb).symm))

#print axioms frozenP0Split31
#print axioms frozenP0Split_projector31
#print axioms frozenP0ActualEndIso31
end Axis.Hyper.Blocks
end HigherReconstruction.Characteristic.K
end
