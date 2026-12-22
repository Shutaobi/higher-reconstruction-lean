import HigherReconstruction.HHPeriodTriangles
import HigherReconstruction.DiagonalBRTVActualOriginalPeriodicNativeTest31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! Each original integral shift gives an actual homogeneous
isomorphism in the corresponding native periodic Cat, preserving
the original classes and both compositions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T

theorem actualNativeTestPeriodicShifts31 (h : T.Shifts) : (C₀).Shifts := by
  intro X n
  obtain ⟨Y,a,b,ha,hb⟩ := h X n
  refine ⟨Y,⟨⟨(gr Y X n a).val,(gr X Y (-n) b).val,
    (gr Y X n a).property,(gr X Y (-n) b).property,?_,?_⟩⟩⟩
  · calc
      _ = (gr Y Y 0 (T.comp (neg_add_cancel n) b a)).val :=
        actualTableRawSumMul_at_to31 (actualTableHOnly31 T) (neg_add_cancel n) b a
      _ = (C₀).one Y := (congrArg (fun z => (gr Y Y 0 z).val) ha).trans
        (actualTablePeriodicHGradeEquiv_one_val31 T (actualNativeTestHGradedDist31 T) Y)
  · calc
      _ = (gr X X 0 (T.comp (add_neg_cancel n) a b)).val :=
        actualTableRawSumMul_at_to31 (actualTableHOnly31 T) (add_neg_cancel n) a b
      _ = (C₀).one X := (congrArg (fun z => (gr X X 0 z).val) hb).trans
        (actualTablePeriodicHGradeEquiv_one_val31 T (actualNativeTestHGradedDist31 T) X)

#print axioms actualNativeTestPeriodicShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
