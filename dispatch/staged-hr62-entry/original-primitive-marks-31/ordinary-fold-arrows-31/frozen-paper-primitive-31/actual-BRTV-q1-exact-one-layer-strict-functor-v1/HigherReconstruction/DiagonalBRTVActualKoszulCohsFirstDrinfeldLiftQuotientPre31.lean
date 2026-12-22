import HigherReconstruction.DiagonalBRTVConeOverClassFromRoofIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftDirectEveryArrowRoof31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDrinfeldLiftShifts31

/-! Every actual closed arrow in the first sized quotient has its
represented cone via its original projective strict numerator.
The exact original first ordinary localization is the sole named
input here, used to produce the native roof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

variable [Fintype I]
variable (a : Affine F)
variable (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F))

include a h in
theorem actualKoszulCohsFirstDrinfeldLiftCones31 : Q.dg.Cones := by
  intro A B f
  let J := actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q
  let x : J.obj A ⟶ J.obj B := Table.degreeZero f
  obtain ⟨T,s,g,hs,he⟩ := actualKoszulCohsFirstDrinfeldLiftDirectEveryArrowRoof31 Q a h x
  have hi : IsIso (J.map s) := actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31 Q s hs
  have hc := actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q g
  have hx : Q.dg.ConeOverClass31 (Table.degreeZero f) (actualKoszulCohsProjectiveCone31 g) :=
    Table.coneOverClass_of_roofIso31 (J.map s) (J.map g) (Table.degreeZero f) he hi hc
  exact ⟨actualKoszulCohsProjectiveCone31 g,(Table.coneOverClass31_hasCone f _).mp hx⟩

include a h in
theorem actualKoszulCohsFirstDrinfeldLiftPretriangulated31 : Q.dg.Pretriangulated :=
  ⟨actualKoszulCohsFirstDrinfeldLiftShifts31 Q,actualKoszulCohsFirstDrinfeldLiftCones31 Q a h⟩

#print axioms actualKoszulCohsFirstDrinfeldLiftCones31
#print axioms actualKoszulCohsFirstDrinfeldLiftPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
