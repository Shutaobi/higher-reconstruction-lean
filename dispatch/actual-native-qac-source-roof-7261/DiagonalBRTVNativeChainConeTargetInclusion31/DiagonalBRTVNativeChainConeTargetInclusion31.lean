import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The literal target inclusion into the very same native cone; the
second coordinate is zero, with the standard signed differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

def actualNativeChainConeTargetInclusion31 {A B : BoundedCoh R} (f : A ⟶ B) :
    B ⟶ chainCone31 f := by
  let F : Chain A.cochain B.cochain := f
  exact (show Chain B.cochain (chainCone31 f).cochain from {
    app i := (LinearMap.id : B.cochain.X i →ₗ[R] B.cochain.X i).prod
      (0 : B.cochain.X i →ₗ[R] A.cochain.X (i+1))
    comm i x := by
      change (B.cochain.d i x + F.app (i+1) 0, -A.cochain.d (i+1) 0) =
        (B.cochain.d i x,0)
      simp only [map_zero, add_zero, neg_zero] })

theorem actualNativeChainConeTargetInclusion_app31 {A B : BoundedCoh R} (f : A ⟶ B)
    (i : ℤ) (x : B.cochain.X i) :
    (show Chain B.cochain (chainCone31 f).cochain from
      actualNativeChainConeTargetInclusion31 f).app i x = (x,0) := rfl

#print axioms actualNativeChainConeTargetInclusion31
#print axioms actualNativeChainConeTargetInclusion_app31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
