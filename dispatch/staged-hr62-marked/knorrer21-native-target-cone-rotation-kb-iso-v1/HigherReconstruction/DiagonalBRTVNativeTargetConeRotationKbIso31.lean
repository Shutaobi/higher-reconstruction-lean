import HigherReconstruction.DiagonalBRTVNativeTargetConeRotationExactMaps31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! The original 2012 homotopy, transported through the checked
source alignment, makes the marked rotation projector invertible
in the actual native K^b, before either localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (NativeHomotopic Kbounded chainToKb chainToKb_map_eq_iff)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeTargetRotation_contract31 {A B : BoundedCoh R} (f : A ⟶ B) :
    NativeHomotopic (A:=actualNativeRotationCone31 f) (B:=actualNativeRotationCone31 f)
      (𝟙 (actualNativeRotationCone31 f))
      (actualNativeRotationProject31 f ≫ actualNativeRotationSection31 f) := by
  let D := actualNativeRotationCone31 f
  let F := ofChain (A:=A) (B:=B) f
  let H (i : ℤ) : D.cochain.X (i+1) →ₗ[R] D.cochain.X i :=
    NativeCone31.targetInCone31_homotopy F.val F.property i
  refine ⟨H,?_⟩
  intro i x
  exact (NativeCone31.targetInCone31_contract F.val F.property i x).symm

def actualNativeTargetRotationKbIso31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (chainToKb R).obj (actualNativeRotationCone31 f) ≅
      (chainToKb R).obj (nativeShift31 A 1) := by
  let D := actualNativeRotationCone31 f
  let X := nativeShift31 A 1
  let q : BoundedCoh R ⥤ Kbounded R := chainToKb R
  let p : D ⟶ X := actualNativeRotationProject31 f
  let j : X ⟶ D := actualNativeRotationSection31 f
  have hLeft : NativeHomotopic (A:=D) (B:=D) (𝟙 D) (p ≫ j) := actualNativeTargetRotation_contract31 f
  have hRight : j ≫ p = 𝟙 X := actualNativeRotationSection_project31 f
  refine (show q.obj D ≅ q.obj X from {
    hom := q.map p
    inv := q.map j
    hom_inv_id := ?_
    inv_hom_id := ?_ })
  · calc
      _ = q.map (p ≫ j) := (CategoryTheory.Functor.map_comp q p j).symm
      _ = q.map (𝟙 D) := ((chainToKb_map_eq_iff (𝟙 D) (p ≫ j)).mpr hLeft).symm
      _ = _ := CategoryTheory.Functor.map_id q D
  · calc
      _ = q.map (j ≫ p) := (CategoryTheory.Functor.map_comp q j p).symm
      _ = q.map (𝟙 X) := congrArg (fun w : X ⟶ X => q.map w) hRight
      _ = _ := CategoryTheory.Functor.map_id q X

#print axioms actualNativeTargetRotation_contract31
#print axioms actualNativeTargetRotationKbIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
