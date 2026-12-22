import HigherReconstruction.DiagonalBRTVNativeConeTargetInCancellation31
import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! Identify the two actual source endpoint conventions for rotation.
The old computed homogeneous target-inclusion cone is the literal
cone of the original chain inclusion, and the old signed one-shift
has the identical components of the actual integral [1]. This is a
native cone comparison, with no cohomological or geometric Dist input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeTargetCone_eq_homogeneous31 {A B : BoundedCoh R} (f : A ⟶ B) :
    chainCone31 (actualNativeChainConeTargetInclusion31 f) =
      NativeCone31.targetInCone31 (ofChain (A:=A) (B:=B) f).val
        (ofChain (A:=A) (B:=B) f).property := rfl

def actualNativeShiftOneOldToIntegralIso31 (A : BoundedCoh R) :
    shiftOne31 A ≅ nativeShift31 A 1 where
  hom := (show Chain (shiftOne31 A).cochain (nativeShift31 A 1).cochain from {
    app _ := LinearMap.id
    comm i x := by
      change (nativeShift31 A 1).cochain.d i x = -A.cochain.d (i+1) x
      exact actualNativeShiftOneSigned_d31 A i x })
  inv := (show Chain (nativeShift31 A 1).cochain (shiftOne31 A).cochain from {
    app _ := LinearMap.id
    comm i x := by
      change -A.cochain.d (i+1) x = (nativeShift31 A 1).cochain.d i x
      exact (actualNativeShiftOneSigned_d31 A i x).symm })
  hom_inv_id := rfl
  inv_hom_id := rfl

#print axioms actualNativeTargetCone_eq_homogeneous31
#print axioms actualNativeShiftOneOldToIntegralIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
