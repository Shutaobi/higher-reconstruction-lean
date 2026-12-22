import HigherReconstruction.DiagonalBRTVNativeKbIntegralShiftMap31
import HigherReconstruction.DiagonalBRTVNativeIntegralShiftZeroAddNatIso31

/-! The zero and addition comparisons descend on the actual homotopy
quotient. An object is the literal old label; naturality is checked
on a represented arrow, using fullness of the same chainToKb. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable (R : Type u) [CommRing R]

local notation "Qk" => chainToKb R
local notation "Vk" => actualNativeKbIntegralShift31 R
local notation "Sr" => nativeShiftBoundedFunctor31 R

def actualNativeKbIntegralShiftZeroNatIso31 :
    Vk 0 ≅ 𝟭 (Kbounded R) :=
  NatIso.ofComponents (fun
    | ⟨A⟩ => (Qk).mapIso (actualNativeIntegralShiftZeroObjectIso31 A)) (by
      rintro ⟨A⟩ ⟨B⟩ f
      obtain ⟨g,rfl⟩ := (Qk).map_surjective f
      let e := actualNativeIntegralShiftZeroNatIso31 R
      change (Vk 0).map ((Qk).map g) ≫ (Qk).map (e.hom.app B) =
        (Qk).map (e.hom.app A) ≫ (Qk).map g
      rw [actualNativeKbIntegralShift_map_chain31, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun h : (Sr 0).obj A ⟶ B => (Qk).map h) (e.hom.naturality g))

def actualNativeKbIntegralShiftAddNatIso31 (r s : ℤ) :
    Vk r ⋙ Vk s ≅ Vk (r+s) :=
  NatIso.ofComponents (fun
    | ⟨A⟩ => (Qk).mapIso (actualNativeIntegralShiftAddObjectIso31 A r s)) (by
      rintro ⟨A⟩ ⟨B⟩ f
      obtain ⟨g,rfl⟩ := (Qk).map_surjective f
      let e := actualNativeIntegralShiftAddNatIso31 R r s
      change (Vk s).map ((Vk r).map ((Qk).map g)) ≫ (Qk).map (e.hom.app B) =
        (Qk).map (e.hom.app A) ≫ (Vk (r+s)).map ((Qk).map g)
      simp only [actualNativeKbIntegralShift_map_chain31]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun h : ((Sr r) ⋙ (Sr s)).obj A ⟶ (Sr (r+s)).obj B => (Qk).map h)
        (e.hom.naturality g))

theorem actualNativeKbIntegralShiftZero_hom_chain31 (A : BoundedCoh R) :
    (actualNativeKbIntegralShiftZeroNatIso31 R).hom.app ((Qk).obj A) =
      (Qk).map (actualNativeIntegralShiftZeroObjectIso31 A).hom := rfl

theorem actualNativeKbIntegralShiftAdd_hom_chain31 (A : BoundedCoh R) (r s : ℤ) :
    (actualNativeKbIntegralShiftAddNatIso31 R r s).hom.app ((Qk).obj A) =
      (Qk).map (actualNativeIntegralShiftAddObjectIso31 A r s).hom := rfl

#print axioms actualNativeKbIntegralShiftZeroNatIso31
#print axioms actualNativeKbIntegralShiftAddNatIso31
#print axioms actualNativeKbIntegralShiftZero_hom_chain31
#print axioms actualNativeKbIntegralShiftAdd_hom_chain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
