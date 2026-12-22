import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeBoundedShift31

/-! The actual second projection of the literal native cone has target
the original BoundedCoh signed shift by one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeShiftOneSigned_d31 (A : BoundedCoh R) (i : ℤ)
    (a : A.cochain.X (i+1)) :
    (nativeShift31 A 1).cochain.d i a = -A.cochain.d (i+1) a := by
  change degreeSign R (1 : ℤ) • A.cochain.d (i+1) a = -A.cochain.d (i+1) a
  have hs : degreeSign R (1 : ℤ) = -1 := by simp [degreeSign]
  rw [hs, neg_smul, one_smul]

def actualNativeChainConeSourceProjection31 {A B : BoundedCoh R} (f : A ⟶ B) :
    chainCone31 f ⟶ nativeShift31 A 1 :=
  (show Chain (chainCone31 f).cochain (nativeShift31 A 1).cochain from {
    app i := LinearMap.snd R (B.cochain.X i) (A.cochain.X (i+1))
    comm i := by
      rintro ⟨_,a⟩
      change (nativeShift31 A 1).cochain.d i a = -A.cochain.d (i+1) a
      exact actualNativeShiftOneSigned_d31 A i a })

theorem actualNativeChainConeSourceProjection_app31 {A B : BoundedCoh R}
    (f : A ⟶ B) (i : ℤ) (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    (show Chain (chainCone31 f).cochain (nativeShift31 A 1).cochain from
      actualNativeChainConeSourceProjection31 f).app i (b,a) = a := rfl

#print axioms actualNativeShiftOneSigned_d31
#print axioms actualNativeChainConeSourceProjection31
#print axioms actualNativeChainConeSourceProjection_app31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
