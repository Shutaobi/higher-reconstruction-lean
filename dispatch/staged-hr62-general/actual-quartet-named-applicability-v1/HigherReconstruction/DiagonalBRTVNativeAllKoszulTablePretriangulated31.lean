import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulSignedShiftCycles31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31

/-! True pretriangulation of the *actual* all-bounded strict table and its
prescribed Hom lift. This has no perfect-subcategory localization content. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
open TableHomLift31 (liftTable liftTable_pretriangulated31)

theorem nativeAllKoszulCones31 : (actualKoszulCohsTable31 F).Cones := by
  intro A B f
  obtain ⟨g,hg⟩ := nativeAllKoszulSourceStrictCycle_surj31 (A:=A) (B:=B) f
  exact ⟨nativeKoszulCone31 g,nativeAllKoszulConeTest31 g,
    (nativeAllKoszulConeTest_f31 g).trans hg,nativeAllKoszulConeRepresents31 g⟩

theorem nativeAllKoszulPretriangulated31 : (actualKoszulCohsTable31 F).Pretriangulated :=
  ⟨nativeAllKoszulShifts31,nativeAllKoszulCones31⟩

theorem nativeAllKoszulLiftPretriangulated31 : (liftTable (actualKoszulCohsTable31 F)).Pretriangulated :=
  liftTable_pretriangulated31 nativeAllKoszulPretriangulated31

#print axioms nativeAllKoszulCones31
#print axioms nativeAllKoszulPretriangulated31
#print axioms nativeAllKoszulLiftPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
