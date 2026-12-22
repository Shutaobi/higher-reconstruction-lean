import HigherReconstruction.DiagonalBRTVMarkedConeClass31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawClassMapAt31

/-! Represent the original strict cone at its unraised, explicitly
typed ordinary class. No lifted functor, raised category, or mark
appears in this declaration. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F
set_option maxRecDepth 4700

theorem nativeAllKoszulRawMapAt_representsCone31
    {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (L).ConeOverClass31 (X:=A) (Y:=B)
      (nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f)
      (nativeKoszulCone31 f) := by
  let c : (L).Test A B (nativeKoszulCone31 f) := nativeAllKoszulConeTest31 f
  let mk : (L).ZMap A B 0 → (L).Hom A B 0 := fun z => Table.degreeZero z
  have e : c.f = nativeAllKoszulSourceStrictCycle31 f := nativeAllKoszulConeTest_f31 f
  have hc : mk c.f = mk (nativeAllKoszulSourceStrictCycle31 f) := congrArg mk e
  have hmap : nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f =
      mk (nativeAllKoszulSourceStrictCycle31 f) :=
    nativeAllKoszulRawMapAt_read31 (A:=A) (B:=B) f
  exact ⟨c, hc.trans hmap.symm, nativeAllKoszulConeRepresents31 f⟩

#print axioms nativeAllKoszulRawMapAt_representsCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
