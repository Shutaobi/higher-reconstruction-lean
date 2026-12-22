import HigherReconstruction.DiagonalBRTVNativeKbQuasiPostCancel31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftOne31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! Rotation in the actual signed native cone: the cone of the exact
target inclusion B→Cone(f) contracts onto the literal signed A[1].
The usual formula is implemented before passage to the original qAc. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}
variable (f : A ⟶ B)

def nativeTargetInConeProjection31 : chainCone31 (chainConeTargetIn31 f) ⟶ shiftOne31 A :=
  (show Chain (chainCone31 (chainConeTargetIn31 f)).cochain (shiftOne31 A).cochain from {
    app i := (LinearMap.snd R _ _).comp (LinearMap.fst R _ _)
    comm i := by
      rintro ⟨⟨b,a⟩,z⟩
      change -A.cochain.d (i+1) a = -A.cochain.d (i+1) a + 0
      rw [add_zero] })

def nativeTargetInConeSection31 : shiftOne31 A ⟶ chainCone31 (chainConeTargetIn31 f) :=
  (show Chain (shiftOne31 A).cochain (chainCone31 (chainConeTargetIn31 f)).cochain from {
    app i := ((0 : A.cochain.X (i+1) →ₗ[R] B.cochain.X i).prod LinearMap.id).prod (-(f.app (i+1)))
    comm i := by
      intro a
      apply Prod.ext
      · apply Prod.ext
        · change (B.cochain.d i 0 + f.app (i+1) a) + -(f.app (i+1) a) = 0
          rw [map_zero, zero_add, add_neg_cancel]
        · change -A.cochain.d (i+1) a + 0 = -A.cochain.d (i+1) a
          rw [add_zero]
      · change -B.cochain.d (i+1) (-(f.app (i+1) a)) =
          -(f.app (i+1+1) (-A.cochain.d (i+1) a))
        rw [map_neg, neg_neg, f.comm, map_neg, neg_neg] })

theorem nativeTargetInCone_sectionProjection31 :
    NativeHomotopic (A:=shiftOne31 A) (B:=shiftOne31 A)
      (nativeTargetInConeSection31 f ≫ nativeTargetInConeProjection31 f) (𝟙 (shiftOne31 A)) := by
  refine ⟨fun _ => 0,?_⟩
  intro i a
  change a-a = (shiftOne31 A).cochain.d i 0 + 0
  rw [sub_self, map_zero, add_zero]

theorem nativeTargetInCone_projectionSection31 :
    NativeHomotopic (A:=chainCone31 (chainConeTargetIn31 f)) (B:=chainCone31 (chainConeTargetIn31 f))
      (𝟙 (chainCone31 (chainConeTargetIn31 f)))
      (nativeTargetInConeProjection31 f ≫ nativeTargetInConeSection31 f) := by
  let X := chainCone31 (chainConeTargetIn31 f)
  let H (i : ℤ) : X.cochain.X (i+1) →ₗ[R] X.cochain.X i :=
    (0 : _ →ₗ[R] (chainCone31 f).cochain.X i).prod ((LinearMap.fst R _ _).comp (LinearMap.fst R _ _))
  refine ⟨H,?_⟩
  rintro i ⟨⟨b,a⟩,z⟩
  have hd : X.cochain.d i (H i ((b,a),z)) = ((b,0),-B.cochain.d (i+1) b) := by
    apply Prod.ext
    · apply Prod.ext
      · change (B.cochain.d i 0 + f.app (i+1) 0) + b = b
        simp only [map_zero, zero_add]
      · change -A.cochain.d (i+1) 0 + 0 = 0
        rw [map_zero, neg_zero, add_zero]
    · rfl
  change (((b,a),z) : X.cochain.X (i+1)) - ((0,a),-f.app (i+1+1) a) =
    @Add.add (X.cochain.X (i+1)) _ (X.cochain.d i (H i ((b,a),z)))
      ((0,0),(B.cochain.d (i+1) b + f.app (i+1+1) a) + z)
  rw [hd]
  apply Prod.ext
  · apply Prod.ext
    · change b-0 = b+0
      rw [sub_zero, add_zero]
    · change a-a = 0+0
      rw [sub_self, add_zero]
  · change z - (-f.app (i+1+1) a) =
      -B.cochain.d (i+1) b + (B.cochain.d (i+1) b + f.app (i+1+1) a + z)
    abel

def nativeTargetInConeIsoShift31 :
    (qAc R).obj (chainCone31 (chainConeTargetIn31 f)) ≅ (qAc R).obj (shiftOne31 A) where
  hom := (qAc R).map (nativeTargetInConeProjection31 f)
  inv := (qAc R).map (nativeTargetInConeSection31 f)
  hom_inv_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact (qAc_eq_of_nativeHomotopy (nativeTargetInCone_projectionSection31 f)).symm
  inv_hom_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact qAc_eq_of_nativeHomotopy (nativeTargetInCone_sectionProjection31 f)

#print axioms nativeTargetInConeProjection31
#print axioms nativeTargetInCone_projectionSection31
#print axioms nativeTargetInConeIsoShift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
