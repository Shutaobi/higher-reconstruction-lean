import D5GeoKMW4NativeSpecialization
import D5GeoKMW4ActualProductUniversal

/-! A34 old-base equality as bundled maps before any coefficient is evaluated. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance base34ThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance base34ThirdSelf : Module (ThirdPivot c i) (ThirdPivot c i) :=
  @Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))
local instance base34ThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (base34ThirdSelf c i).toDistribMulAction
local instance base34FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance base34FourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance base34FourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (base34FourthSelf c i).toDistribMulAction


def w4OldAmbientOnA4Prev : B4 K →+* FourthPreviousOpen c i :=
  (three34Open c i).comp ((w4PivotNative c i).comp (ambientToE4 K))

theorem w4OldAmbientOnA4Prev_baseHom :
    (w4OldAmbientOnA4Prev c i).comp (w4ProductOldBase K) =
      (three34Coeff c i).comp (w4OldNative c i) := by
  calc
    _ = (three34Open c i).comp ((w4PivotNative c i).comp (w4UniversalOldToPivot K)) := rfl
    _ = (three34Open c i).comp ((fourthPivotScalar c i).comp (w4OldNative c i)) :=
      congrArg (fun F : OldVChart K →+* FourthPivot c i => (three34Open c i).comp F)
        (w4Native_old_square c i).symm
    _ = _ := rfl

theorem w4OldAmbientOnA4Prev_base (a : OldVChart K) :
    w4OldAmbientOnA4Prev c i (w4ProductOldBase K a) = three34Coeff c i (w4OldNative c i a) :=
  congrArg (fun F : OldVChart K →+* FourthPreviousOpen c i => F a)
    (w4OldAmbientOnA4Prev_baseHom c i)

#print axioms w4OldAmbientOnA4Prev
#print axioms w4OldAmbientOnA4Prev_baseHom
#print axioms w4OldAmbientOnA4Prev_base

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
