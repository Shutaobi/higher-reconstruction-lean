import HigherReconstruction.DiagonalBRTVNativeHomotopyPushout31

/-! The literal pushout chosen for first-localization roofs also
carries the second Verdier denominators. This file gives the native
chain maps for its cone comparison, with the unavoidable minus sign
on the shared source block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R] {Z A B : BoundedCoh R}
variable (s : Z ⟶ A) (f : Z ⟶ B)

abbrev PushInBCone31 : BoundedCoh R :=
  chainCone31 (show B ⟶ pushout31 s f from pushInB31 s f)

def perfOreConeProjection31 : PushInBCone31 s f ⟶ chainCone31 s :=
  (show Chain (PushInBCone31 s f).cochain (chainCone31 s).cochain from {
    app i := (((LinearMap.snd R _ _).comp (LinearMap.fst R _ _)).comp (LinearMap.fst R _ _)).prod
      (-((LinearMap.snd R _ _).comp (LinearMap.fst R _ _)))
    comm i := by
      rintro ⟨⟨⟨b,a⟩,z⟩,w⟩
      apply Prod.ext
      · change A.cochain.d i a + s.app (i+1) (-z) = (A.cochain.d i a + -(s.app (i+1) z)) + 0
        rw [map_neg,add_zero]
      · change -Z.cochain.d (i+1) (-z) = -(-(Z.cochain.d (i+1) z) + 0)
        rw [map_neg,add_zero] })

def perfOreConeSection31 : chainCone31 s ⟶ PushInBCone31 s f :=
  (show Chain (chainCone31 s).cochain (PushInBCone31 s f).cochain from {
    app i := (((0 : (chainCone31 s).cochain.X i →ₗ[R] B.cochain.X i).prod (LinearMap.fst R _ _)).prod
      (-(LinearMap.snd R _ _))).prod ((f.app (i+1)).comp (LinearMap.snd R _ _))
    comm i := by
      rintro ⟨a,z⟩
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · change (B.cochain.d i 0 + f.app (i+1) (-z)) + f.app (i+1) z = 0
            rw [map_zero,zero_add,map_neg,neg_add_cancel]
          · change (A.cochain.d i a + -(s.app (i+1) (-z))) + 0 = A.cochain.d i a + s.app (i+1) z
            rw [map_neg,neg_neg,add_zero]
        · change -Z.cochain.d (i+1) (-z) + 0 = -(-Z.cochain.d (i+1) z)
          rw [map_neg,add_zero]
      · change -B.cochain.d (i+1) (f.app (i+1) z) = f.app (i+1+1) (-Z.cochain.d (i+1) z)
        rw [f.comm,map_neg] })

theorem perfOreConeProjection_app31 (i : ℤ) (b : B.cochain.X i) (a : A.cochain.X i)
    (z : Z.cochain.X (i+1)) (w : B.cochain.X (i+1)) :
    (perfOreConeProjection31 s f).app i (((b,a),z),w) = (a,-z) := rfl

theorem perfOreConeSection_app31 (i : ℤ) (a : A.cochain.X i) (z : Z.cochain.X (i+1)) :
    (perfOreConeSection31 s f).app i (a,z) = (((0,a),-z),f.app (i+1) z) := rfl

#print axioms perfOreConeProjection_app31
#print axioms perfOreConeSection_app31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
end
