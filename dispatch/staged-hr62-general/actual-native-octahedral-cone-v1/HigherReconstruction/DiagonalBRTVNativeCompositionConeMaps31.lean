import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The actual outer two cones of two composable native maps. The
elementary octahedral comparison keeps the original cone conventions. 
Its retraction chain maps are literal matrices, not chosen images in
some independent triangulated category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R}
variable (f : A ⟶ B) (g : B ⟶ C)

def nativeCompositionConeMap31 : chainCone31 f ⟶ chainCone31 (f ≫ g) :=
  (show Chain (chainCone31 f).cochain (chainCone31 (f ≫ g)).cochain from {
    app i := ((g.app i).comp (LinearMap.fst R _ _)).prod (LinearMap.snd R _ _)
    comm i := by
      rintro ⟨b,a⟩
      apply Prod.ext
      · change C.cochain.d i (g.app i b) + (f ≫ g).app (i+1) a =
          g.app (i+1) (B.cochain.d i b + f.app (i+1) a)
        have hcomp : (f ≫ g).app (i+1) a = g.app (i+1) (f.app (i+1) a) := rfl
        rw [hcomp, map_add, g.comm]
      · rfl })

def nativeCompositionConeProjection31 :
    chainCone31 (nativeCompositionConeMap31 f g) ⟶ chainCone31 g :=
  (show Chain (chainCone31 (nativeCompositionConeMap31 f g)).cochain (chainCone31 g).cochain from {
    app i := ((LinearMap.fst R _ _).comp (LinearMap.fst R _ _)).prod
      (((LinearMap.fst R _ _).comp (LinearMap.snd R _ _)) +
        (f.app (i+1)).comp ((LinearMap.snd R _ _).comp (LinearMap.fst R _ _)))
    comm i := by
      rintro ⟨⟨c,a⟩,⟨b,z⟩⟩
      apply Prod.ext
      · change C.cochain.d i c + g.app (i+1) (b + f.app (i+1) a) =
          (C.cochain.d i c + (f ≫ g).app (i+1) a) + g.app (i+1) b
        have hcomp : (f ≫ g).app (i+1) a = g.app (i+1) (f.app (i+1) a) := rfl
        rw [hcomp, map_add]
        abel
      · change -B.cochain.d (i+1) (b + f.app (i+1) a) =
          -(B.cochain.d (i+1) b + f.app (i+1+1) z) +
            f.app (i+1+1) (-A.cochain.d (i+1) a + z)
        rw [map_add, f.comm, map_add, map_neg]
        abel })

def nativeCompositionConeSection31 :
    chainCone31 g ⟶ chainCone31 (nativeCompositionConeMap31 f g) :=
  (show Chain (chainCone31 g).cochain (chainCone31 (nativeCompositionConeMap31 f g)).cochain from {
    app i := ((LinearMap.fst R _ _).prod (0 : _ →ₗ[R] A.cochain.X (i+1))).prod
      ((LinearMap.snd R _ _).prod (0 : _ →ₗ[R] A.cochain.X (i+1+1)))
    comm i := by
      rintro ⟨c,b⟩
      apply Prod.ext
      · apply Prod.ext
        · change (C.cochain.d i c + (f ≫ g).app (i+1) 0) + g.app (i+1) b =
            C.cochain.d i c + g.app (i+1) b
          rw [map_zero, add_zero]
        · change -A.cochain.d (i+1) 0 + 0 = 0
          rw [map_zero, neg_zero, add_zero]
      · apply Prod.ext
        · change -(B.cochain.d (i+1) b + f.app (i+1+1) 0) = -B.cochain.d (i+1) b
          rw [map_zero, add_zero]
        · change -(-A.cochain.d (i+1+1) 0) = 0
          rw [map_zero, neg_zero, neg_zero] })

theorem nativeCompositionConeProjection_app31 (i : ℤ)
    (c : C.cochain.X i) (a : A.cochain.X (i+1))
    (b : B.cochain.X (i+1)) (z : A.cochain.X (i+1+1)) :
    (nativeCompositionConeProjection31 f g).app i ((c,a),(b,z)) = (c,b + f.app (i+1) a) := rfl

theorem nativeCompositionConeSection_app31 (i : ℤ)
    (c : C.cochain.X i) (b : B.cochain.X (i+1)) :
    (nativeCompositionConeSection31 f g).app i (c,b) = ((c,0),(b,0)) := rfl

#print axioms nativeCompositionConeMap31
#print axioms nativeCompositionConeProjection_app31
#print axioms nativeCompositionConeSection_app31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
