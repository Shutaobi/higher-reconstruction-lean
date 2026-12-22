import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedClassValues31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedClassMapAt31

/-! Combine the two exact one-stage reads on the same fixed endpoints,
without elaborating an equality with a composed functor in its head. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

theorem nativeAllKoszulLiftedStrictValue_map31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeAllKoszulLiftedRawMapAt31 (A:=A) (B:=B) f =
      nativeAllKoszulLiftedStrictValue31 (A:=A) (B:=B) f :=
  (nativeAllKoszulLiftedRawMapAt_read31 (A:=A) (B:=B) f).trans
    (congrArg (fun x : (L).Hom A B 0 => liftHZeroValue31 (L) (A:=A) (B:=B) x)
      (nativeAllKoszulRawMapAt_read31 (A:=A) (B:=B) f))

#print axioms nativeAllKoszulLiftedStrictValue_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
