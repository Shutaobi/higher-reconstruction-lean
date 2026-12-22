import HigherReconstruction.DiagonalBRTVNativeKbIntegralShiftZeroAddNatIso31
import HigherReconstruction.DiagonalBRTVNativeIntegralShiftZeroAddCoherence31

/-! Coherence of the actual zero and addition isomorphisms on K^b.
On each literal label the whole diagram is that on the same bounded
cochain, mapped by chainToKb. [1] remains the one in 9722. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable (R : Type u) [CommRing R]

local notation "Qk" => chainToKb R
local notation "Vk" => actualNativeKbIntegralShift31 R
local notation "ck" => actualNativeKbIntegralShiftAddNatIso31 R
local notation "zk" => actualNativeKbIntegralShiftZeroNatIso31 R

theorem actualNativeKbIntegralShiftAdd_zeroLeft31 (X : Kbounded R) (r : ℤ) :
    (ck 0 r).hom.app X ≫ eqToHom (congrArg (fun t : ℤ => (Vk t).obj X) (zero_add r)) =
      (Vk r).map ((zk).hom.app X) := by
  obtain ⟨A⟩ := X
  change (Qk).map (actualNativeIntegralShiftAddObjectIso31 A 0 r).hom ≫
      eqToHom (congrArg (fun t : ℤ => (Vk t).obj ((Qk).obj A)) (zero_add r)) =
    (Vk r).map ((Qk).map (actualNativeIntegralShiftZeroObjectIso31 A).hom)
  rw [actualNativeKbIntegralShift_param_chain31 A (zero_add r), actualNativeKbIntegralShift_map_chain31,
    ← Functor.map_comp]
  exact congrArg (fun h : nativeShift31 (nativeShift31 A 0) r ⟶ nativeShift31 A r =>
    (Qk).map h) (actualNativeIntegralShiftAdd_zeroLeft31 A r)

theorem actualNativeKbIntegralShiftAdd_zeroRight31 (X : Kbounded R) (r : ℤ) :
    (ck r 0).hom.app X ≫ eqToHom (congrArg (fun t : ℤ => (Vk t).obj X) (add_zero r)) =
      (zk).hom.app ((Vk r).obj X) := by
  obtain ⟨A⟩ := X
  change (Qk).map (actualNativeIntegralShiftAddObjectIso31 A r 0).hom ≫
      eqToHom (congrArg (fun t : ℤ => (Vk t).obj ((Qk).obj A)) (add_zero r)) =
    (Qk).map (actualNativeIntegralShiftZeroObjectIso31 (nativeShift31 A r)).hom
  rw [actualNativeKbIntegralShift_param_chain31 A (add_zero r), ← Functor.map_comp]
  exact congrArg (fun h : nativeShift31 (nativeShift31 A r) 0 ⟶ nativeShift31 A r =>
    (Qk).map h) (actualNativeIntegralShiftAdd_zeroRight31 A r)

theorem actualNativeKbIntegralShiftAdd_assoc31 (X : Kbounded R) (r s t : ℤ) :
    (Vk t).map ((ck r s).hom.app X) ≫ (ck (r+s) t).hom.app X ≫
        eqToHom (congrArg (fun j : ℤ => (Vk j).obj X) (add_assoc r s t)) =
      (ck s t).hom.app ((Vk r).obj X) ≫ (ck r (s+t)).hom.app X := by
  obtain ⟨A⟩ := X
  change (Vk t).map ((Qk).map (actualNativeIntegralShiftAddObjectIso31 A r s).hom) ≫
      (Qk).map (actualNativeIntegralShiftAddObjectIso31 A (r+s) t).hom ≫
      eqToHom (congrArg (fun j : ℤ => (Vk j).obj ((Qk).obj A)) (add_assoc r s t)) =
    (Qk).map (actualNativeIntegralShiftAddObjectIso31 (nativeShift31 A r) s t).hom ≫
      (Qk).map (actualNativeIntegralShiftAddObjectIso31 A r (s+t)).hom
  rw [actualNativeKbIntegralShift_param_chain31 A (add_assoc r s t), actualNativeKbIntegralShift_map_chain31,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun h : nativeShift31 (nativeShift31 (nativeShift31 A r) s) t ⟶
      nativeShift31 A (r+(s+t)) => (Qk).map h) (actualNativeIntegralShiftAdd_assoc31 A r s t)

#print axioms actualNativeKbIntegralShiftAdd_zeroLeft31
#print axioms actualNativeKbIntegralShiftAdd_zeroRight31
#print axioms actualNativeKbIntegralShiftAdd_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
