import HigherReconstruction.DiagonalBRTVConeOverClassFromRoofIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictNumeratorCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDrinfeldLiftShifts31

/-! Every closed arrow of the actual sized first quotient gets an
actual represented cone via its native strict numerator. Only
the exact named first ordinary localization clause is supplied. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (a : Affine F)
variable (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F))

include a h in
theorem actualKoszulCohsFirstDrinfeldLiftCones31 : Q.dg.Cones := by
  intro A B f
  let J := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q
  let W := actualKoszulCohsHZeroQuasi31 F
  let Jₛ := actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q
  let x : Jₛ.obj A ⟶ Jₛ.obj B := Table.degreeZero f
  obtain ⟨T,s,g,hs,he⟩ := actualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31 Q a h x
  letI : J.IsLocalization W := h
  have hi : IsIso (Jₛ.map s) :=
    Localization.inverts J W ((actualKoszulCohsStrictToHZero31 F).map s)
      ((actualKoszulCohsProjectiveQuasi31 F).map_mem_map (actualKoszulCohsStrictToHZero31 F) s hs)
  have hc := actualKoszulCohsFirstDrinfeldLiftStrictNumeratorCone31 Q g
  have hx : Q.dg.ConeOverClass31 (Table.degreeZero f) (actualKoszulCohsProjectiveCone31 g) :=
    Table.coneOverClass_of_roofIso31 (Jₛ.map s) (Jₛ.map g) (Table.degreeZero f) he hi hc
  exact ⟨actualKoszulCohsProjectiveCone31 g,(Table.coneOverClass31_hasCone f _).mp hx⟩

include a h in
theorem actualKoszulCohsFirstDrinfeldLiftPretriangulated31 : Q.dg.Pretriangulated :=
  ⟨actualKoszulCohsFirstDrinfeldLiftShifts31 Q,actualKoszulCohsFirstDrinfeldLiftCones31 Q a h⟩

#print axioms actualKoszulCohsFirstDrinfeldLiftCones31
#print axioms actualKoszulCohsFirstDrinfeldLiftPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
