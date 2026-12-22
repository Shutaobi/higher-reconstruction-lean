import HigherReconstruction.DiagonalFrozenPrintedPrimitive31
import HigherReconstruction.DiagonalFrozenActualPrintedP0Projector31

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

variable [CharZero k] (ad : Adapted T b)

def frozenP0ActualEndIso31 :
    Iso (Upper.Endk (algebraMap k (R k I)) (B.frozenP0Object31 hb)) (B.frozenP031 ad).algebra :=
  (B.frozenP0Split31 hb).realize (Differential.ordinaryIso hb) (B.frozenP031 ad)
    (Subtype.ext ((B.frozenP0_value31 ad).trans (B.frozenP0Split_projector31 hb).symm))

#print axioms frozenP0ActualEndIso31
end Axis.Hyper.Blocks
end HigherReconstruction.Characteristic.K
end
