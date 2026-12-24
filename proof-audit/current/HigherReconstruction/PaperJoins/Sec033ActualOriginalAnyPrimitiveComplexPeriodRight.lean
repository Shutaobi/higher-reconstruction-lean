import HigherReconstruction.PaperJoins.Sec033ActualMarkedKSSamePrimitiveComparison
import HigherReconstruction.PaperJoins.Sec033ActualOriginalRawComplexPeriodRight
import HigherReconstruction.PaperJoins.Sec031OriginalStandaloneAnyPrimitiveOnlyNamedLiterature

/-! The complete complex scope of the marked Remark 3.3: arbitrary
actual primitive summands in the original Koszul factorizations.
Primitive idempotents give local H0 by the already checked actual
finite-corner and mathlib Fitting proof. The comparison to the chosen
primitive uses the newly checked marked KS span. Thus the only
additional hypothesis over unmarked Proposition 3.1 is the actual
strict U-linear comparison of the original two primitive dg Ends. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open PointRecovery PointRecovery.Morita
open DiagonalPowerBoxes DiagonalMixed
universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

theorem originalAnyActualPrimitiveFixedPeriodRemark33
    (A : Split ℂ I J) (B : Split ℂ I' J')
    (U : Probe (R ℂ I) (curvature A.potential))
    (V : Probe (R ℂ I') (curvature B.potential))
    (rU : (PointRecovery.Morita.pair (algebraMap ℂ (R ℂ I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (rV : (PointRecovery.Morita.pair (algebraMap ℂ (R ℂ I')) V
      (PointRecovery.point B.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (z : ActualPeriodMarkedZigzag33
      (⟨Endk (algebraMap ℂ (R ℂ I)) U,literalProbePeriodicDG33 (algebraMap ℂ (R ℂ I)) U⟩:
        ActualPeriodMarkedObject33 ℂ)
      (⟨Endk (algebraMap ℂ (R ℂ I')) V,literalProbePeriodicDG33 (algebraMap ℂ (R ℂ I')) V⟩:
        ActualPeriodMarkedObject33 ℂ))
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ku : FixedPeriodParityKellerInput33 ℂ A.residual B.residual)
    (dr : ActualRelativeNativeDRPiZeroInput33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      ∃ e : MvPowerSeries B.residual ℂ ≃ₐ[ℂ] MvPowerSeries A.residual ℂ,e B.h=A.h := by
  let fit := Table.fittingRegularInputFromPinnedMathlib31 ℂ
  have hu := A.originalRawPrimitiveIdempotentLocal31 U rU fit
  have hv := B.originalRawPrimitiveIdempotentLocal31 V rV fit
  have a := A.originalRawLocalPrimitiveMarkedEndComparison33 U rU.retract hu
  have b := B.originalRawLocalPrimitiveMarkedEndComparison33 V rV.retract hv
  exact A.originalRawFixedPeriodRemark33 B (a.symm.trans (z.trans b)) hCF ku dr

#print axioms originalAnyActualPrimitiveFixedPeriodRemark33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
