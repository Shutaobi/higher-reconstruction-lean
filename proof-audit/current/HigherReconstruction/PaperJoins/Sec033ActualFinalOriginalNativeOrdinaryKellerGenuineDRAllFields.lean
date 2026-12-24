import HigherReconstruction.PaperJoins.Sec033ActualFinalOriginalRightGenuineDRWrappers
import HigherReconstruction.PaperJoins.Sec033ActualNativeOrdinaryParityKellerPort

/-! Original Remark 3.3, full arbitrary-field scope, using the named
ordinary strictly unital field-linear parity minimal-model theorem in its
native cochain formulation and DR only on the genuine restricted-operation
Maurer–Cartan simplicial sets. In particular, existence of a project-specific
coefficient packet, a period-linear Taylor comparison of minimal models, an
inverse of a relative L∞ morphism, or a post-transport strict DG zigzag is
not a premise here. The conclusion is an actual algebra automorphism after
identifying the two residual variable spaces; no unit multiplier is allowed.

External named field-theoretic premises are countable-subfield embedding in
ℂ, Chevalley constructibility, and affine Nullstellensatz. The complex
formality input is the published real CF identity (7) in its existing
normalized convention. See the imported native port for the exact
Keller/Lefèvre-Hasegawa ordinary field theorem and strict-unit comparison. -/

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

section AllFields
universe w w'
variable {k : Type} [Field k] [CharZero k]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
theorem originalRawFixedPeriodRemarkNativeAllFields33
    (A : Split k I J) (B : Split k I' J')
    (zPrim : ActualPeriodMarkedZigzag33 A.originalRawMarkedPrimitive33 B.originalRawMarkedPrimitive33)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ext : Universal k ℂ) (ch : ChevalleyOpen k)
    (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
    (ku : NativeOrdinaryParityCommonKeller33 k A.residual B.residual)
    (kuC : NativeOrdinaryParityCommonKeller33 ℂ A.residual B.residual)
    (dr : ActualGenuineRestrictedOpsDR33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      (∃ e : MvPowerSeries B.residual k ≃ₐ[k] MvPowerSeries A.residual k,e B.h=A.h) :=
  A.originalRawFixedPeriodRemarkAllFieldsGenuineDR33 B zPrim hCF ext ch nul ku.toStored33 kuC.toStored33 dr

theorem originalAnyActualPrimitiveFixedPeriodRemarkNativeAllFields33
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
    (ku : NativeOrdinaryParityCommonKeller33 k A.residual B.residual)
    (kuC : NativeOrdinaryParityCommonKeller33 ℂ A.residual B.residual)
    (dr : ActualGenuineRestrictedOpsDR33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      (∃ e : MvPowerSeries B.residual k ≃ₐ[k] MvPowerSeries A.residual k,e B.h=A.h) :=
  A.originalAnyActualPrimitiveFixedPeriodRemarkAllFieldsGenuineDR33 B U V rU rV z hCF ext ch nul ku.toStored33 kuC.toStored33 dr

end AllFields

#print axioms originalRawFixedPeriodRemarkNativeAllFields33
#print axioms originalAnyActualPrimitiveFixedPeriodRemarkNativeAllFields33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
