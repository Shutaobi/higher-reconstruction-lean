import D5GeoKMW4NativeSpecialization
import D5GeoKMW4ActualProductUniversal
import D5GeoKMAdjacent45ResidualOverlap

/-! W4 ambient restriction into the fourth pivot, isolated from A45 transport. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance a45SplitBaseFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a45SplitBaseFourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a45SplitBaseFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a45SplitBaseFourthSelf c i).toDistribMulAction
local instance a45SplitBaseFifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance a45SplitBaseFifthSelf : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance a45SplitBaseFifthAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (a45SplitBaseFifthSelf c i).toDistribMulAction
local instance a45SplitBaseFourthOpenRing : CommRing (FourthNextOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fourthPivotQ c i)))
local instance a45SplitBaseFifthOpenRing : CommRing (FifthPreviousOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fifthPivotP c i)))

def w4A45NativeRead4 : E4 K →+* FourthNextOpen c i :=
  (a45Open4 c i).comp (w4PivotNative c i)

def w4OldAmbientOnA4 : B4 K →+* FourthNextOpen c i :=
  (w4A45NativeRead4 c i).comp (ambientToE4 K)

/-- Postcompose the original equality of algebra maps before applying at an element. -/
theorem w4A45AmbientOnA4_baseHom :
    (w4OldAmbientOnA4 c i).comp (w4ProductOldBase K) =
      (a45Coeff4 c i).comp (w4OldNative c i) := by
  calc
    _ = (a45Open4 c i).comp ((w4PivotNative c i).comp (w4UniversalOldToPivot K)) := rfl
    _ = (a45Open4 c i).comp ((fourthPivotScalar c i).comp (w4OldNative c i)) :=
      congrArg (fun f : OldVChart K →+* FourthPivot c i => (a45Open4 c i).comp f)
        (w4Native_old_square c i).symm
    _ = _ := rfl

/-- The same original old coordinates on the left chart. -/
theorem w4A45AmbientOnA4_base (a : OldVChart K) :
    w4OldAmbientOnA4 c i (w4ProductOldBase K a) = a45Coeff4 c i (w4OldNative c i a) :=
  congrArg (fun f : OldVChart K →+* FourthNextOpen c i => f a) (w4A45AmbientOnA4_baseHom c i)

#print axioms w4OldAmbientOnA4
#print axioms w4A45AmbientOnA4_baseHom
#print axioms w4A45AmbientOnA4_base

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
