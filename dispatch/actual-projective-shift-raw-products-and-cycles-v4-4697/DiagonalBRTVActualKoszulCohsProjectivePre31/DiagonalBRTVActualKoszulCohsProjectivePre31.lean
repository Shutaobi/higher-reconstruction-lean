import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveShiftCycles31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictRepresentatives31

/-! Arbitrary closed arrows in the original projective Cohs table are strict K arrows, so the actual native Cone Test with checked matrix inverse and the actual integral shifts prove this same table pretriangulated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k]  {F : P k I}

theorem actualKoszulCohsProjectiveCones31 :
    (actualKoszulFiniteProjectiveCohsTable31 F).Cones := by
  intro A B x
  obtain ⟨f,rfl⟩ := actualKoszulCohsHZero_strictCycleSurj31 (A:=A) (B:=B) x
  exact ⟨actualKoszulCohsProjectiveCone31 f,
    actualKoszulCohsProjectiveConeTest31 f,actualKoszulCohsProjectiveConeTest_f31 f,
    actualKoszulCohsProjectiveConeRepresents31 f⟩

theorem actualKoszulCohsProjectivePretriangulated31 :
    (actualKoszulFiniteProjectiveCohsTable31 F).Pretriangulated :=
  ⟨actualKoszulCohsProjectiveShifts31,actualKoszulCohsProjectiveCones31⟩

#print axioms actualKoszulCohsProjectiveCones31
#print axioms actualKoszulCohsProjectivePretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
