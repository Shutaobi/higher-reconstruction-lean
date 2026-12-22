import HigherReconstruction.DiagonalBRTVLiteralTargetDualGeneratorScalar21

/-! Read the same checked native literal scalar after applying the
original chart to the actual model identity. Keep the coefficient
ring's scalar action on the homogeneous native slot explicit. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (Ar)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]

theorem literalNativeStrictScalar_chartModelId21
    (φ : k →+* A) (F a : A) (Q : Label F) :
    let one : Ar (castProbe Q) (castProbe Q) 0 := (modelCat φ F).dg.id Q
    ((literalNativeStrictScalar21 φ F a).z Q).val = (chart φ F).e Q Q 0 (a • one) := rfl

#print axioms literalNativeStrictScalar_chartModelId21
end HigherReconstruction.PointRecovery.Morita.Z2
end
