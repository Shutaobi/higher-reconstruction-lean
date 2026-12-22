import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveShiftMatrix31

/-! The actual projective Cohs table has every original signed shift, assembling the same two strict cycle matrix identities. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsProjectiveShift_has31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).Shift (actualKoszulCohsProjectiveShift31 A n) A n :=
  (actualKoszulCohsProjectiveShiftMatrix31 A n).hasShift

theorem actualKoszulCohsProjectiveShifts31 :
    (actualKoszulFiniteProjectiveCohsTable31 F).Shifts :=
  fun A n => ⟨actualKoszulCohsProjectiveShift31 A n,actualKoszulCohsProjectiveShift_has31 A n⟩

#print axioms actualKoszulCohsProjectiveShift_has31
#print axioms actualKoszulCohsProjectiveShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
