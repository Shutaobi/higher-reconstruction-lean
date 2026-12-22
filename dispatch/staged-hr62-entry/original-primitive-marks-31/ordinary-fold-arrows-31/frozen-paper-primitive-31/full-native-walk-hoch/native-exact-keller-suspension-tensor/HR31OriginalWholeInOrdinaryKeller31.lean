import HigherReconstruction.DiagonalWalkLiteralKellerMarkedTensor31
import HigherReconstruction.HRMarkedOriginalWholeInDense31

/-! Use the printed marked whole-point inclusion, its actual
degreewise fullness and its already verified split-generation evidence.
Keller is applied to its same ordinary normalized restriction, and the
native H result and original normalized unit follow on that map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open PointRecovery.Morita.Hoch Table.Graph Table.Walk
open DiagonalClasses

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 156000
set_option maxRecDepth 4500

theorem originalWholeIn_markedPoint31 : (C.wholeIn.obj ()).val = PointRecovery.point C.hb := rfl

theorem originalWholeIn_degreewise_full31 (r : ℤ) :
    Function.Bijective (C.wholeIn.push () () r) := C.whole_total () () r

theorem originalWholeIn_ordinaryTensorKeller31 (law : LiteralKellerOrdinarySplitGeneration31.{u,v} k)
    (r : ℤ) : Function.Bijective (nativeOrdinaryLowenTensorPullH31 C.whole_total r) :=
  law C.wholeIn C.whole_total (originalWholeIn_generates_inside31 C) r

theorem originalWholeIn_nativeKeller31 (law : LiteralKellerOrdinarySplitGeneration31.{u,v} k)
    (r : ℤ) : Function.Bijective (actualWalkPullH31 C.whole_total r) :=
  actualWalkPullH_bij_of_ordinaryLowenTensor31 C.whole_total r (originalWholeIn_ordinaryTensorKeller31 C law r)

theorem originalWholeIn_normalizedUnit31 :
    nativeOrdinaryLowenTensorPullH31 C.whole_total 0
      (onH (nativeOrdinaryLowenTensorChain31 C.geometry.dg) 0 (nativeHochActualTensorUnit31 C.geometry.dg)) =
      onH (nativeOrdinaryLowenTensorChain31 (Table.single (ordinaryAlgebra b))) 0
        (nativeHochActualTensorUnit31 (Table.single (ordinaryAlgebra b))) :=
  nativeOrdinaryLowenTensorUnit_pull_H31 C.whole_total

theorem originalWholeIn_nativeClass31 (x : Table.Walk.Cycle C.geometry.dg 0) :
    actualWalkPullH31 C.whole_total 0 (actualWalkClass31 x) =
      actualWalkClass31 (Table.Walk.Cycle.restrict C.whole_total x) :=
  actualWalkPullH31_literal C.whole_total x

#print axioms originalWholeIn_markedPoint31
#print axioms originalWholeIn_degreewise_full31
#print axioms originalWholeIn_ordinaryTensorKeller31
#print axioms originalWholeIn_nativeKeller31
#print axioms originalWholeIn_normalizedUnit31
#print axioms originalWholeIn_nativeClass31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
