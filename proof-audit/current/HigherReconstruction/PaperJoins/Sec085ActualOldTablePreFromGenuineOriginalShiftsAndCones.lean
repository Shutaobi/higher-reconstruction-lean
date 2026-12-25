import HigherReconstruction.PaperJoins.Sec085GenuineOldReadImpliesConeConvention
import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVPeriod

/-! The actual raw table of a genuine graded source is pretriangulated
once its original shifts and cones are known. Lift both original
shift inverse classes through the degreewise cohomology equivalence.
For cones keep the exact originally prescribed closed first arrow,
then use the genuine coordinate cone convention proved above. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
universe u v
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
variable {k : Type u} [Field k] {O : Type v}
variable {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
variable (A : DG k C)

theorem actualOldTableShiftsFromOriginalGradeInverses85 (sh : C.Shifts) :
    A.chain.table.Shifts := by
  intro X n
  obtain ⟨Y,⟨e⟩⟩ := sh X n
  obtain ⟨a,ha⟩ := (A.gradeClass Y X n).surjective ⟨e.hom,e.grade⟩
  obtain ⟨b,hb⟩ := (A.gradeClass X Y (-n)).surjective ⟨e.inv,e.cog⟩
  refine ⟨Y,a,b,(A.gradeClass Y Y 0).injective (Subtype.ext ?_),
    (A.gradeClass X X 0).injective (Subtype.ext ?_)⟩
  · rw [A.grade_comp,ha,hb]
    change C.mul e.hom e.inv = (A.zeroClass Y Y (A.chain.table.ident Y)).val
    rw [A.unitClass]
    exact e.left
  · rw [A.grade_comp,hb,ha]
    change C.mul e.inv e.hom = (A.zeroClass X X (A.chain.table.ident X)).val
    rw [A.unitClass]
    exact e.right

theorem actualOldTablePretriangulatedFromGenuineOriginalShiftsCones85
    (sh : C.Shifts) (co : C.Cones) (rd : GenuineOldPeriodicDGRead85 A) :
    A.chain.table.Pretriangulated := by
  refine ⟨actualOldTableShiftsFromOriginalGradeInverses85 A sh,?_⟩
  intro X Y f
  obtain ⟨Z,b,c,t⟩ := co (A.gradeClass X Y 0 (Table.degreeZero f)).val
    (A.gradeClass X Y 0 (Table.degreeZero f)).property
  exact ⟨Z,(actualGenuineOldReadImpliesConeConvention85 A rd X Y Z f).mp ⟨b,c,t⟩⟩

#print axioms actualOldTableShiftsFromOriginalGradeInverses85
#print axioms actualOldTablePretriangulatedFromGenuineOriginalShiftsCones85
end HigherReconstruction.Periodic.Cat.DG
end
