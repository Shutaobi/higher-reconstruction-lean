import HigherReconstruction.DiagonalBRTVNativeCompositionConeMaps31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! The explicit homotopy is zero except for the actual A-entry of the
first outer cone, which is inserted into the A-entry of the second.
It exhibits the literal cofiber of Cone(f)→Cone(gf) as Cone(g). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R}
variable (f : A ⟶ B) (g : B ⟶ C)

theorem nativeCompositionCone_sectionProjection31 :
    NativeHomotopic (A:=chainCone31 g) (B:=chainCone31 g)
      (nativeCompositionConeSection31 f g ≫ nativeCompositionConeProjection31 f g)
      (𝟙 (chainCone31 g)) := by
  refine ⟨fun _ => 0,?_⟩
  rintro i ⟨c,b⟩
  change ((c,b + f.app (i+1+1) 0) : (chainCone31 g).cochain.X (i+1)) - (c,b) =
    (chainCone31 g).cochain.d i 0 + 0
  simp only [map_zero, add_zero, sub_self]

theorem nativeCompositionCone_projectionSection31 :
    NativeHomotopic
      (A:=chainCone31 (nativeCompositionConeMap31 f g))
      (B:=chainCone31 (nativeCompositionConeMap31 f g))
      (𝟙 (chainCone31 (nativeCompositionConeMap31 f g)))
      (nativeCompositionConeProjection31 f g ≫ nativeCompositionConeSection31 f g) := by
  let X := chainCone31 (nativeCompositionConeMap31 f g)
  let H (i : ℤ) : X.cochain.X (i+1) →ₗ[R] X.cochain.X i :=
    (0 : _ →ₗ[R] (chainCone31 (f ≫ g)).cochain.X i).prod
      ((0 : _ →ₗ[R] B.cochain.X (i+1)).prod ((LinearMap.snd R _ _).comp (LinearMap.fst R _ _)))
  refine ⟨H,?_⟩
  rintro i ⟨⟨c,a⟩,⟨b,z⟩⟩
  have hd : X.cochain.d i (H i ((c,a),(b,z))) =
      ((0,a),(-f.app (i+1+1) a,A.cochain.d (i+1+1) a)) := by
    apply Prod.ext
    · apply Prod.ext
      · change (C.cochain.d i 0 + (f ≫ g).app (i+1) 0) + g.app (i+1) 0 = 0
        simp only [map_zero, add_zero]
      · change -A.cochain.d (i+1) 0 + a = a
        rw [map_zero, neg_zero, zero_add]
    · apply Prod.ext
      · change -(B.cochain.d (i+1) 0 + f.app (i+1+1) a) = -f.app (i+1+1) a
        rw [map_zero, zero_add]
      · change -(-A.cochain.d (i+1+1) a) = A.cochain.d (i+1+1) a
        exact neg_neg _
  change (((c,a),(b,z)) : X.cochain.X (i+1)) -
      ((c,0),(b + f.app (i+1+1) a,0)) =
    @Add.add (X.cochain.X (i+1)) _ (X.cochain.d i (H i ((c,a),(b,z))))
      ((0,0),(0,-A.cochain.d (i+1+1) a + z))
  rw [hd]
  apply Prod.ext
  · apply Prod.ext
    · change c-c = 0 + 0
      rw [sub_self, add_zero]
    · change a-0 = a+0
      rw [sub_zero, add_zero]
  · apply Prod.ext
    · change b - (b + f.app (i+1+1) a) = -f.app (i+1+1) a + 0
      abel
    · change z - 0 = A.cochain.d (i+1+1) a + (-A.cochain.d (i+1+1) a + z)
      abel

def nativeCompositionConeIso31 :
    (qAc R).obj (chainCone31 (nativeCompositionConeMap31 f g)) ≅
      (qAc R).obj (chainCone31 g) where
  hom := (qAc R).map (nativeCompositionConeProjection31 f g)
  inv := (qAc R).map (nativeCompositionConeSection31 f g)
  hom_inv_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact (qAc_eq_of_nativeHomotopy (nativeCompositionCone_projectionSection31 f g)).symm
  inv_hom_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact qAc_eq_of_nativeHomotopy (nativeCompositionCone_sectionProjection31 f g)

#print axioms nativeCompositionCone_projectionSection31
#print axioms nativeCompositionConeIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
