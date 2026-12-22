import HigherReconstruction.DiagonalBRTVLiteralRestoredSplitReturn21
import HigherReconstruction.DiagonalBRTVSingHull

/-! Return to the original coefficient field before applying the same
normalizer and marking the same stabilized residue in the ordinary model.
The original quotient presentation is transported, not chosen a second time. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian
open ContactDescent.Small ContactDescent.Small.Bridge
open PointRecovery PointRecovery.Morita
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 4300

variable {k k₀ : Type} [Field k] [CharZero k] [Field k₀]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

private theorem normalized_source_congr21
    {D E : Split k I J} (h : D = E) {R : Type} [CommRing R] [Algebra k R]
    (e : R ≃ₐ[k] Hyp D.potential) :
    HEq (BRTV.Source.presentation D e)
      (BRTV.Source.presentation E
        (Eq.mp (congrArg (fun S : Split k I J => R ≃ₐ[k] Hyp S.potential) h) e)) := by
  cases h
  rfl

private theorem normalized_fold_congr21 {D E : Split k I J} (h : D = E) :
    HEq ((BRTV.ordinary D.normalized.potential).includeFree.obj
      (PointRecovery.point D.normalized.chart.hb))
      ((BRTV.ordinary E.normalized.potential).includeFree.obj
        (PointRecovery.point E.normalized.chart.hb)) := by
  cases h
  rfl

variable (D : Split k I J) (f : k₀ →+* k) (q : P k₀ I)
  (hq : MvPowerSeries.map f q = D.potential)

theorem restored_change_same_normalized21 :
    ((D.restored f q hq).change f).normalized = D.normalized :=
  congrArg (fun S : Split k I J => S.normalized) (restored_change_same_split21 D f q hq)

theorem restored_change_same_normalized_source21
    {R : Type} [CommRing R] [Algebra k R] (e : R ≃ₐ[k] Hyp D.potential) :
    HEq (BRTV.Source.presentation D e)
      (BRTV.Source.presentation ((D.restored f q hq).change f)
        (Eq.mp (congrArg (fun S : Split k I J => R ≃ₐ[k] Hyp S.potential)
          (restored_change_same_split21 D f q hq).symm) e)) :=
  normalized_source_congr21 (restored_change_same_split21 D f q hq).symm e

theorem restored_change_same_normalized_fold21 :
    HEq ((BRTV.ordinary D.normalized.potential).includeFree.obj
      (PointRecovery.point D.normalized.chart.hb))
      ((BRTV.ordinary ((D.restored f q hq).change f).normalized.potential).includeFree.obj
        (PointRecovery.point ((D.restored f q hq).change f).normalized.chart.hb)) :=
  normalized_fold_congr21 (restored_change_same_split21 D f q hq).symm

#print axioms restored_change_same_normalized21
#print axioms restored_change_same_normalized_source21
#print axioms restored_change_same_normalized_fold21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
