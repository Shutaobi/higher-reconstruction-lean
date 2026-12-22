import HigherReconstruction.DiagonalBRTVTableHomLiftConeAtClass31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawMapAtCone31

/-! Read the actual raised class in one step as the existing linear
class lift of the exact unraised class. This is definitionally the same
strict ingress map; no composite of concrete functors is elaborated here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftHZeroEquiv31 liftHZero_coneOverClassAt31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L₀" => actualKoszulCohsTable31 F
local notation "L₁" => liftTable (actualKoszulCohsTable31 F)
set_option maxRecDepth 4700

abbrev nativeAllKoszulLiftedStrictClassForCone31
    {A B : KoszulBounded31 F} (f : A ⟶ B) : (L₁).Hom A B 0 :=
  liftHZeroEquiv31 (L₀) A B (nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f)

theorem nativeAllKoszulLiftedStrictClass_representsCone31
    {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (L₁).ConeOverClass31 (X:=A) (Y:=B)
      (nativeAllKoszulLiftedStrictClassForCone31 f) (nativeKoszulCone31 f) :=
  liftHZero_coneOverClassAt31 (T:=L₀) (A:=A) (B:=B) (Z:=nativeKoszulCone31 f)
    (nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f)
    (nativeAllKoszulRawMapAt_representsCone31 f)

#print axioms nativeAllKoszulLiftedStrictClassForCone31
#print axioms nativeAllKoszulLiftedStrictClass_representsCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
