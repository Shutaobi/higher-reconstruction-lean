import HigherReconstruction.DiagonalBRTVNativeKbIntegralShiftZeroAddCoherence31
import Mathlib.CategoryTheory.Shift.Basic

/-! Exact shift data on the original K^b. Mathlib's addition
comparison points from the sum shift to the composite shift, so it
is the inverse of the already proved degree-cast comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u v

private theorem actualNativeKbShiftCore_invPath31 {C : Type v} [Category C]
    {X Y Z : C} (a : X ≅ Y) (b : X ≅ Z) (e : Y ⟶ Z)
    (h : a.hom ≫ e = b.hom) : a.inv = e ≫ b.inv := by
  calc
    a.inv = a.inv ≫ (b.hom ≫ b.inv) := by rw [b.hom_inv_id, Category.comp_id]
    _ = a.inv ≫ (a.hom ≫ e) ≫ b.inv := by rw [h]
    _ = e ≫ b.inv := by simp only [← Category.assoc, a.inv_hom_id, Category.id_comp]

variable (R : Type u) [CommRing R]
local notation "Vk" => actualNativeKbIntegralShift31 R
local notation "ck" => actualNativeKbIntegralShiftAddNatIso31 R
local notation "zk" => actualNativeKbIntegralShiftZeroNatIso31 R

private theorem actualNativeKbShiftCore_zero_add_hom31 (X : Kbounded R) (r : ℤ) :
    (ck 0 r).inv.app X =
      eqToHom (congrArg (fun j : ℤ => (Vk j).obj X) (zero_add r)) ≫
        (Vk r).map ((zk).inv.app X) :=
  actualNativeKbShiftCore_invPath31 ((ck 0 r).app X)
    ((Vk r).mapIso ((zk).app X)) _
    (actualNativeKbIntegralShiftAdd_zeroLeft31 R X r)

private theorem actualNativeKbShiftCore_add_zero_hom31 (X : Kbounded R) (r : ℤ) :
    (ck r 0).inv.app X =
      eqToHom (congrArg (fun j : ℤ => (Vk j).obj X) (add_zero r)) ≫
        (zk).inv.app ((Vk r).obj X) :=
  actualNativeKbShiftCore_invPath31 ((ck r 0).app X)
    ((zk).app ((Vk r).obj X)) _
    (actualNativeKbIntegralShiftAdd_zeroRight31 R X r)

private theorem actualNativeKbShiftCore_assoc_hom31 (X : Kbounded R) (r s t : ℤ) :
    (ck (r+s) t).inv.app X ≫ (Vk t).map ((ck r s).inv.app X) =
      eqToHom (congrArg (fun j : ℤ => (Vk j).obj X) (add_assoc r s t)) ≫
        (ck r (s+t)).inv.app X ≫ (ck s t).inv.app ((Vk r).obj X) := by
  let a : (Vk t).obj ((Vk s).obj ((Vk r).obj X)) ≅ (Vk ((r+s)+t)).obj X :=
    ((Vk t).mapIso ((ck r s).app X)).trans ((ck (r+s) t).app X)
  let b : (Vk t).obj ((Vk s).obj ((Vk r).obj X)) ≅ (Vk (r+(s+t))).obj X :=
    ((ck s t).app ((Vk r).obj X)).trans ((ck r (s+t)).app X)
  let e : (Vk ((r+s)+t)).obj X ⟶ (Vk (r+(s+t))).obj X :=
    eqToHom (congrArg (fun j : ℤ => (Vk j).obj X) (add_assoc r s t))
  have h : a.hom ≫ e = b.hom :=
    (Category.assoc _ _ _).trans (actualNativeKbIntegralShiftAdd_assoc31 R X r s t)
  exact actualNativeKbShiftCore_invPath31 a b e h

def actualNativeKbShiftMkCore31 : ShiftMkCore (Kbounded R) ℤ where
  F := Vk
  zero := zk
  add r s := (ck r s).symm
  assoc_hom_app := fun r s t X => actualNativeKbShiftCore_assoc_hom31 R X r s t
  zero_add_hom_app := fun r X => actualNativeKbShiftCore_zero_add_hom31 R X r
  add_zero_hom_app := fun r X => actualNativeKbShiftCore_add_zero_hom31 R X r

#print axioms actualNativeKbShiftMkCore31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
