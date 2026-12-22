import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedClassValues31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31

/-! Read the same actual all-K degree-zero classes in the Hom-raised table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31
universe u t w
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

theorem nativeAllKoszulLiftedStrictValue_map31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeAllKoszulFullRawLiftedHZero31 F).map f = nativeAllKoszulLiftedStrictValue31 f := rfl

#print axioms nativeAllKoszulLiftedStrictValue_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
