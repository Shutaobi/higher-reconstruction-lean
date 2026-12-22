import HigherReconstruction.HRMarkedNativeOneObjectGraded
import HigherReconstruction.DiagonalGraphMatrix
import HigherReconstruction.DiagonalPaintUnits

/-!
# The two original endpoint decoders with the native signed model

The verified all-graded Frame model has exactly the paper's
smallValues and fullValues, including the original distinguished
units. Its decoder reads signed cochains at each actual endpoint.
Nothing here assumes or constructs the independent stabilized P₀
comparison, nor a graph between the two endpoint models.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table
open DiagonalBar.Paint DiagonalBar.Paint.Signed Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600

theorem audit_original_reduced_native_values :
    (auditNativeOneObjectModel (frame C.ad)).groups = C.smallValues :=
  congrArg (MonoObject.values (source C.ad)) (reduced_one C)

theorem audit_original_ordinary_native_values (b₀ : I → P k I) :
    (auditNativeOneObjectModel (fullFrame b₀)).groups = fullValues b₀ :=
  congrArg (MonoObject.values (fullSource b₀)) (matrix_one b₀)

def auditOriginalReducedNativeDecoder :
    Decoder (auditNativeOneObjectModel (frame C.ad)) C.smallValues
      ((source C.ad).bar.cycles (-1)) ((source C.ad).bar.cls (-1)) (frame C.ad).Taylor :=
  MonoObject.Coordinates.decoder (auditNativeOneObjectCoordinates (frame C.ad)) (reduced_one C)

def auditOriginalOrdinaryNativeDecoder (b₀ : I → P k I) :
    Decoder (auditNativeOneObjectModel (fullFrame b₀)) (fullValues b₀)
      ((fullSource b₀).bar.cycles (-1)) ((fullSource b₀).bar.cls (-1)) (fullFrame b₀).Taylor :=
  MonoObject.Coordinates.decoder (auditNativeOneObjectCoordinates (fullFrame b₀)) (matrix_one b₀)

#print axioms audit_original_reduced_native_values
#print axioms audit_original_ordinary_native_values
#print axioms auditOriginalReducedNativeDecoder
#print axioms auditOriginalOrdinaryNativeDecoder
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
