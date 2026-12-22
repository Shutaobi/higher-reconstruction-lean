import HigherReconstruction.DiagonalBRTVOriginalCompletedCoefficientMap21

/-! The explicit constant-series dictionary for the original completed
coefficient map, before any label or native cochain is introduced. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
universe u v w

abbrev originalCompletedConstantSeries21 (k : Type u) (I : Type w) [Field k] :
    k →+* P k I :=
  (MvPowerSeries.C : k →+* P k I)

theorem originalCompletedConstantSeries_eq_algebraMap21
    (k : Type u) (I : Type w) [Field k] :
    originalCompletedConstantSeries21 k I = algebraMap k (P k I) := rfl

theorem originalCompletedConstantSeries_comm21
    (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K]
    (c : k) :
    originalCompletedCoefficientMap21 k K I (originalCompletedConstantSeries21 k I c) =
      originalCompletedConstantSeries21 K I (algebraMap k K c) :=
  MvPowerSeries.map_C (algebraMap k K) c

#print axioms originalCompletedConstantSeries_eq_algebraMap21
#print axioms originalCompletedConstantSeries_comm21
end HigherReconstruction.PointRecovery.Morita.Z2
end
