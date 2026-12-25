import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVPeriod

/-! Both genuine inverse maps for every specified shift degree
come directly from the pretriangulated original model. No independent
desuspension on the chosen source, or shift on a different category. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
universe u v
set_option autoImplicit false
variable {k : Type u} [Field k] {O : Type v}
  {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C] (A : DG k C)

theorem actualChosenSourceHasAllShiftsFromNativePre85
    (pre : A.chain.table.Pretriangulated) : C.Shifts := by
  intro X n
  obtain ⟨Z,a,b,ab,ba⟩ := pre.1 X n
  refine ⟨Z,⟨⟨(A.gradeClass Z X n a).val,(A.gradeClass X Z (-n) b).val,
    (A.gradeClass Z X n a).property,(A.gradeClass X Z (-n) b).property,?_,?_⟩⟩⟩
  · exact (A.grade_comp (neg_add_cancel n) b a).symm.trans
      ((congrArg (fun t => (A.gradeClass Z Z 0 t).val) ab).trans (A.unitClass Z))
  · exact (A.grade_comp (add_neg_cancel n) a b).symm.trans
      ((congrArg (fun t => (A.gradeClass X X 0 t).val) ba).trans (A.unitClass X))

#print axioms actualChosenSourceHasAllShiftsFromNativePre85
end HigherReconstruction.Periodic.Cat.DG
end
