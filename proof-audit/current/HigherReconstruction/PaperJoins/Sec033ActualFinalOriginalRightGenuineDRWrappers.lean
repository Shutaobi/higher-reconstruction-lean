import HigherReconstruction.PaperJoins.Sec033ActualOriginalAnyPrimitiveComplexPeriodRight
import HigherReconstruction.PaperJoins.Sec033ActualOriginalRawAndAnyPrimitivePeriodRightAllFields
import HigherReconstruction.PaperJoins.Sec033ActualGenuineRestrictedOpsDRSuppliesImagePort

/-! Final printed raw and arbitrary-primitive fixed-period right
reconstruction, accepting only the named DR component-injectivity
on genuine restricted-operations MC loci. The image-port is supplied
by the verified degreewise curvature presentation equivalence.
No additional theorem about the internal image presentation or strict
inverse of a DR morphism is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes DiagonalMixed
open HigherReconstruction.ContactDescent (RightEq33)
open HigherReconstruction.ContactDescent.Small (Universal)
open HigherReconstruction.Moser.AffineZariski

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

section Complex
universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
theorem originalRawFixedPeriodRemarkGenuineDR33
    (A : Split ℂ I J) (B : Split ℂ I' J')
    (zPrim : ActualPeriodMarkedZigzag33 A.originalRawMarkedPrimitive33 B.originalRawMarkedPrimitive33)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ku : FixedPeriodParityKellerInput33 ℂ A.residual B.residual)
    (dr : ActualGenuineRestrictedOpsDR33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      ∃ e : MvPowerSeries B.residual ℂ ≃ₐ[ℂ] MvPowerSeries A.residual ℂ,e B.h=A.h :=
  A.originalRawFixedPeriodRemark33 B zPrim hCF ku (genuineDR_suppliesImagePort33 dr)

theorem originalAnyActualPrimitiveFixedPeriodRemarkGenuineDR33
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
    (dr : ActualGenuineRestrictedOpsDR33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      ∃ e : MvPowerSeries B.residual ℂ ≃ₐ[ℂ] MvPowerSeries A.residual ℂ,e B.h=A.h :=
  A.originalAnyActualPrimitiveFixedPeriodRemark33 B U V rU rV z hCF ku (genuineDR_suppliesImagePort33 dr)

end Complex

section AllFields
universe w w'
variable {k : Type} [Field k] [CharZero k]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
theorem originalRawFixedPeriodRemarkAllFieldsGenuineDR33
    (A : Split k I J) (B : Split k I' J')
    (zPrim : ActualPeriodMarkedZigzag33 A.originalRawMarkedPrimitive33 B.originalRawMarkedPrimitive33)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ext : Universal k ℂ) (ch : ChevalleyOpen k)
    (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
    (ku : FixedPeriodParityCommonKellerInput33 k A.residual B.residual)
    (kuC : FixedPeriodParityCommonKellerInput33 ℂ A.residual B.residual)
    (dr : ActualGenuineRestrictedOpsDR33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      RightEq33 A.h B.h :=
  A.originalRawFixedPeriodRemarkAllFields33 B zPrim hCF ext ch nul ku kuC (genuineDR_suppliesImagePort33 dr)

theorem originalAnyActualPrimitiveFixedPeriodRemarkAllFieldsGenuineDR33
    (A : Split k I J) (B : Split k I' J')
    (U : Probe (R k I) (curvature A.potential))
    (V : Probe (R k I') (curvature B.potential))
    (rU : (PointRecovery.Morita.pair (algebraMap k (R k I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (rV : (PointRecovery.Morita.pair (algebraMap k (R k I')) V
      (PointRecovery.point B.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (z : ActualPeriodMarkedZigzag33
      (⟨Endk (algebraMap k (R k I)) U,literalProbePeriodicDG33 (algebraMap k (R k I)) U⟩:
        ActualPeriodMarkedObject33 k)
      (⟨Endk (algebraMap k (R k I')) V,literalProbePeriodicDG33 (algebraMap k (R k I')) V⟩:
        ActualPeriodMarkedObject33 k))
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ext : Universal k ℂ) (ch : ChevalleyOpen k)
    (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
    (ku : FixedPeriodParityCommonKellerInput33 k A.residual B.residual)
    (kuC : FixedPeriodParityCommonKellerInput33 ℂ A.residual B.residual)
    (dr : ActualGenuineRestrictedOpsDR33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      RightEq33 A.h B.h :=
  A.originalAnyActualPrimitiveFixedPeriodRemarkAllFields33 B U V rU rV z hCF ext ch nul ku kuC (genuineDR_suppliesImagePort33 dr)

end AllFields

#print axioms originalRawFixedPeriodRemarkGenuineDR33
#print axioms originalAnyActualPrimitiveFixedPeriodRemarkGenuineDR33
#print axioms originalRawFixedPeriodRemarkAllFieldsGenuineDR33
#print axioms originalAnyActualPrimitiveFixedPeriodRemarkAllFieldsGenuineDR33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
