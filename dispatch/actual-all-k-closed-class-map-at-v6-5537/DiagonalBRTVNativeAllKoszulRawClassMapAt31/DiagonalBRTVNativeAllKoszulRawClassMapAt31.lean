import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31

/-! Separate the actual raw class map from its subsequent Hom lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

def nativeAllKoszulRawMapAt31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (L).Hom A B 0 :=
  (nativeAllKoszulFullRawHZero31 F).map (X:=A) (Y:=B) f

theorem nativeAllKoszulRawMapAt_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) := rfl

#print axioms nativeAllKoszulRawMapAt31
#print axioms nativeAllKoszulRawMapAt_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
