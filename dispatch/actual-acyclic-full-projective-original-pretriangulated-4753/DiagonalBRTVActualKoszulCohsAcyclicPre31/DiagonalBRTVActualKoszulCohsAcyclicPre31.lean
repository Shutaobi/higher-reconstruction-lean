import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectivePre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftAcyclic31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeAcyclic31

/-! The precise full subcategory killed by the first dg quotient is
itself pretriangulated. All chosen shifts and represented cones are
restricted from the original native projective Cohs table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k]

abbrev ActualKoszulCohsAcyclicObj31 (F : P k I) :=
  {A : actualKoszulFiniteProjectiveObj31 F // Acyclic A.val.base.cochain}

def actualKoszulCohsAcyclicTable31 (F : P k I) :
    Table.{u,u,u+1} k (ActualKoszulCohsAcyclicObj31 F) :=
  (actualKoszulFiniteProjectiveCohsTable31 F).full (fun A => A.val)

variable {F : P k I}

theorem actualKoszulCohsAcyclicShifts31 : (actualKoszulCohsAcyclicTable31 F).Shifts := by
  intro A n
  exact ⟨⟨actualKoszulCohsProjectiveShift31 A.val n,
    actualKoszulCohsShift_acyclic31 A.val.val n A.property⟩,
    actualKoszulCohsProjectiveShift_has31 A.val n⟩

theorem actualKoszulCohsAcyclicCones31 : (actualKoszulCohsAcyclicTable31 F).Cones := by
  intro A B x
  obtain ⟨f,hf⟩ := actualKoszulCohsHZero_strictCycleSurj31 (A:=A.val) (B:=B.val) x
  let C : ActualKoszulCohsAcyclicObj31 F :=
    ⟨actualKoszulCohsProjectiveCone31 f,
      actualKoszulCohsProjectiveCone_acyclicEndpoints31 f A.property B.property⟩
  let c := actualKoszulCohsProjectiveConeTest31 f
  exact ⟨C,⟨c.f,c.i,c.h,c.dh⟩,(actualKoszulCohsProjectiveConeTest_f31 f).trans hf,
    fun t => actualKoszulCohsProjectiveConeRepresents31 f t.val⟩

theorem actualKoszulCohsAcyclicPretriangulated31 :
    (actualKoszulCohsAcyclicTable31 F).Pretriangulated :=
  ⟨actualKoszulCohsAcyclicShifts31,actualKoszulCohsAcyclicCones31⟩

#print axioms actualKoszulCohsAcyclicTable31
#print axioms actualKoszulCohsAcyclicShifts31
#print axioms actualKoszulCohsAcyclicCones31
#print axioms actualKoszulCohsAcyclicPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
