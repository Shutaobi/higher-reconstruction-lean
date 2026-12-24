import HigherReconstruction.PaperJoins.Sec031OriginalStandaloneAnyActualPrimitiveIdempotent
import HigherReconstruction.PaperJoins.Sec031ActualHZeroRegularFittingFromPinnedMathlib
import HigherReconstruction.PeifferCountOriginal

/-! Printed standalone Proposition 3.1, using the actual primitive retracts
of the original raw stabilized residue fields and only the published generic
single-step Keller minimal-model statements. Internal zigzag induction and
the finite-dimensional regular-module Fitting specialization are supplied
by the actual verified source, not carried as assumptions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open PointRecovery PointRecovery.Morita Characteristic.Upper
open DiagonalPowerBoxes DiagonalCurved DiagonalTower DiagonalDGA DiagonalMixed
open DiagonalRight DiagonalWeights FormalDiagonalHessian DiagonalEnriched
universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem originalStandaloneProposition31AnyPrimitiveOnlyNamedLiterature31
    (A : Split ℂ I J) (B : Split ℂ I' J')
    (U : Probe (R ℂ I) (curvature A.potential))
    (V : Probe (R ℂ I') (curvature B.potential))
    (rU : (PointRecovery.Morita.pair (algebraMap ℂ (R ℂ I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (rV : (PointRecovery.Morita.pair (algebraMap ℂ (R ℂ I')) V
      (PointRecovery.point B.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (z : Zigzag (Endk (algebraMap ℂ (R ℂ I)) U) (Endk (algebraMap ℂ (R ℂ I')) V))
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ex : Kadeishvili.{0,0} ℂ) (cross : Crossing.{0,0} ℂ)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : ActualNativeDRPiZeroInput31 ℂ A.residual) :
    Fintype.card A.residual = Fintype.card B.residual ∧
      A.o.isSome = B.o.isSome ∧ Contact A.h B.h := by
  exact A.originalStandaloneProposition31AnyActualPrimitiveIdempotent31 B U V rU rV
    (Table.fittingRegularInputFromPinnedMathlib31 ℂ) z hCF
    (Kadeishvili.existence ex) (Crossing.transport cross) cmp cos dr

#print axioms originalStandaloneProposition31AnyPrimitiveOnlyNamedLiterature31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
