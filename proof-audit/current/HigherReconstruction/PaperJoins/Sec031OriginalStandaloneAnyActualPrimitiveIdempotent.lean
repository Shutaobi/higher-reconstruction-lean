import HigherReconstruction.PaperJoins.Sec031OriginalRawPrimitiveIdempotentLocalViaFitting
import HigherReconstruction.PaperJoins.Sec031OriginalStandaloneProp31AnyActualKSPrimitive

/-! Printed standalone Proposition 3.1 for arbitrary actual primitive
idempotents in the original full stabilized residue fields: the local
endomorphism result is obtained from finite actual H^0 and the named
finite-length Fitting lemma, not assumed on either object. -/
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

theorem originalStandaloneProposition31AnyActualPrimitiveIdempotent31
    (A : Split ℂ I J) (B : Split ℂ I' J')
    (U : Probe (R ℂ I) (curvature A.potential))
    (V : Probe (R ℂ I') (curvature B.potential))
    (rU : (PointRecovery.Morita.pair (algebraMap ℂ (R ℂ I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (rV : (PointRecovery.Morita.pair (algebraMap ℂ (R ℂ I')) V
      (PointRecovery.point B.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (fit : Table.FittingRegularInput31.{0,0} ℂ)
    (z : Zigzag (Endk (algebraMap ℂ (R ℂ I)) U) (Endk (algebraMap ℂ (R ℂ I')) V))
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ex : Existence ℂ A.residual) (along : Along ℂ A.residual B.residual)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : ActualNativeDRPiZeroInput31 ℂ A.residual) :
    Fintype.card A.residual = Fintype.card B.residual ∧
      A.o.isSome = B.o.isSome ∧ Contact A.h B.h :=
  A.originalStandaloneProposition31AnyActualKSPrimitive31 B U V rU.retract rV.retract
    (A.originalRawPrimitiveIdempotentLocal31 U rU fit)
    (B.originalRawPrimitiveIdempotentLocal31 V rV fit) z hCF ex along cmp cos dr

#print axioms originalStandaloneProposition31AnyActualPrimitiveIdempotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
