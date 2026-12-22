import HigherReconstruction.DiagonalBRTVNativePerfOreConeMaps31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! The original pushout leg after a denominator has exactly the
original denominator cone, by a native homotopy equivalence. This
is an object result before any use of the second localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
open CategoryTheory
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R] {Z A B : BoundedCoh R}
variable (s : Z ⟶ A) (f : Z ⟶ B)

theorem perfOreCone_sectionProjection31 :
    NativeHomotopic (A:=chainCone31 s) (B:=chainCone31 s)
      (perfOreConeSection31 s f ≫ perfOreConeProjection31 s f) (𝟙 (chainCone31 s)) := by
  refine ⟨fun _ => 0,?_⟩
  rintro i ⟨a,z⟩
  change ((a,-(-z)) : (chainCone31 s).cochain.X (i+1)) - (a,z) =
      (chainCone31 s).cochain.d i 0 + 0
  rw [neg_neg,sub_self,map_zero,add_zero]

theorem perfOreCone_projectionSection31 :
    NativeHomotopic (A:=PushInBCone31 s f) (B:=PushInBCone31 s f)
      (𝟙 (PushInBCone31 s f)) (perfOreConeProjection31 s f ≫ perfOreConeSection31 s f) := by
  let X := PushInBCone31 s f
  let H (i : ℤ) : X.cochain.X (i+1) →ₗ[R] X.cochain.X i :=
    (0 : _ →ₗ[R] (pushout31 s f).cochain.X i).prod
        (((LinearMap.fst R _ _).comp (LinearMap.fst R _ _)).comp (LinearMap.fst R _ _))
  refine ⟨H,?_⟩
  rintro i ⟨⟨⟨b,a⟩,z⟩,w⟩
  have hd : X.cochain.d i (H i (((b,a),z),w)) =
      (((b,0),0),-B.cochain.d (i+1) b) := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · change (B.cochain.d i 0 + f.app (i+1) 0) + b = b
          simp only [map_zero,zero_add]
        · change (A.cochain.d i 0 + -(s.app (i+1) 0)) + 0 = 0
          simp only [map_zero,neg_zero,add_zero]
      · change -Z.cochain.d (i+1) 0 + 0 = 0
        rw [map_zero,neg_zero,add_zero]
    · rfl
  change ((((b,a),z),w) : X.cochain.X (i+1)) -
      (((0,a),-(-z)),f.app (i+1+1) (-z)) =
    @Add.add (X.cochain.X (i+1)) _ (X.cochain.d i (H i (((b,a),z),w)))
      (((0,0),0),(B.cochain.d (i+1) b + f.app (i+1+1) z) + w)
  rw [hd]
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · change b-0 = b+0
        rw [sub_zero,add_zero]
      · change a-a = 0+0
        rw [sub_self,add_zero]
    · change z - (-(-z)) = 0+0
      rw [neg_neg,sub_self,add_zero]
  · change w - f.app (i+1+1) (-z) =
      -B.cochain.d (i+1) b + (B.cochain.d (i+1) b + f.app (i+1+1) z + w)
    rw [map_neg]
    abel

def perfOreConeIso31 : (qAc R).obj (PushInBCone31 s f) ≅ (qAc R).obj (chainCone31 s) where
  hom := (qAc R).map (perfOreConeProjection31 s f)
  inv := (qAc R).map (perfOreConeSection31 s f)
  hom_inv_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact (qAc_eq_of_nativeHomotopy (perfOreCone_projectionSection31 s f)).symm
  inv_hom_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact qAc_eq_of_nativeHomotopy (perfOreCone_sectionProjection31 s f)

theorem perfOreCone_leg_iff31 :
    (perfectCone31 R) (show B ⟶ pushout31 s f from pushInB31 s f) ↔ (perfectCone31 R) s :=
  nativePerfectK31_iff_of_derivedIso (perfOreConeIso31 s f)

#print axioms perfOreCone_projectionSection31
#print axioms perfOreCone_leg_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
end
