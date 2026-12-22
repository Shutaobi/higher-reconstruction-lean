import HigherReconstruction.DiagonalSelectedTwOriginal
import HigherReconstruction.DiagonalBRTVStrictCrossingBackwardOnly31

/-! The exact original Theorem 2.1 caller can use the verified
forward composition. Only the single-arrow reverse premise is left
from its former Crossing argument. All other original hypotheses and
the entire original five-condition conclusion are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels Equation Morse)
open ResidueDual.Node.Chart.OneWidth
open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {Z' : Singularity k R'}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

def original_conditions_with_checked_forward31
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (back : CrossingBackward31.{0,0} h) :=
  original_conditions E F M src src' s t roots geoBase kn lh up mixed emb charts unit adj perf
    modules sq G μ scalar cf ex (crossing_from_actual_single_inverse31 back)

#print axioms original_conditions_with_checked_forward31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
