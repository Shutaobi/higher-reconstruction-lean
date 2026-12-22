import D5GeoKMOriginalSixCompletedNativeTripleTensorIso
import D5GeoKMOriginalSixCompletedNativePairSwapNatural

/-! Transport the already proved literal original triple rotation
across the independently constructed native pushout isomorphisms.
This gives the required exact native rotation without comparing
definitional equality of the three large concrete localizations. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalKMSixOldTripleCocycle HROriginalKMSixCompletedTripleMaps HROriginalKMSixCompletedPairSwap
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (a b d : Option (Fin 5))

def originalSixCompletedNativeTripleTransportRotate :
    originalSixCompletedNativeTripleRing c i b d a ⟶ originalSixCompletedNativeTripleRing c i a b d :=
  (originalSixCompletedNativeTripleIso c i b d a).inv ≫
    CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2) ≫
      (originalSixCompletedNativeTripleIso c i a b d).hom

theorem originalSixCompletedNativeTripleTransportRotate_natural :
    (originalSixCompletedNativeTripleIso c i b d a).hom ≫
      originalSixCompletedNativeTripleTransportRotate c i a b d =
    CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2) ≫
      (originalSixCompletedNativeTripleIso c i a b d).hom := by
  simp only [originalSixCompletedNativeTripleTransportRotate, Iso.hom_inv_id_assoc]

theorem originalSixCompletedNativeTripleTransportRotate_pair :
    originalSixCompletedNativeTripleRight c i b d a ≫ originalSixCompletedNativeTripleTransportRotate c i a b d =
      originalSixCompletedNativePairSwap c i a b ≫ originalSixCompletedNativeTripleLeft c i a b d := by
  apply (cancel_epi (originalSixCompletedNativePairIso c i b a).hom).mp
  have h :
      CommRingCat.ofHom (originalSixCompletedTripleTensorRight K b d a c i.1 i.2) ≫
          CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2) =
        CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a b i.1 i.2) ≫
          CommRingCat.ofHom (originalSixCompletedTripleTensorLeft K a b d c i.1 i.2) :=
    CommRingCat.hom_ext (originalSixCompletedTripleTensorRotate_fac K a b d c i.1 i.2)
  calc
    _ = (CommRingCat.ofHom (originalSixCompletedTripleTensorRight K b d a c i.1 i.2) ≫
          (originalSixCompletedNativeTripleIso c i b d a).hom) ≫
        originalSixCompletedNativeTripleTransportRotate c i a b d := by
      rw [originalSixCompletedNativeTripleIso_right, Category.assoc]
    _ = (CommRingCat.ofHom (originalSixCompletedTripleTensorRight K b d a c i.1 i.2) ≫
          CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2)) ≫
        (originalSixCompletedNativeTripleIso c i a b d).hom := by
      rw [Category.assoc, originalSixCompletedNativeTripleTransportRotate_natural, Category.assoc]
    _ = (CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a b i.1 i.2) ≫
          CommRingCat.ofHom (originalSixCompletedTripleTensorLeft K a b d c i.1 i.2)) ≫
        (originalSixCompletedNativeTripleIso c i a b d).hom := by rw [h]
    _ = CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a b i.1 i.2) ≫
        ((originalSixCompletedNativePairIso c i a b).hom ≫ originalSixCompletedNativeTripleLeft c i a b d) := by
      rw [Category.assoc, originalSixCompletedNativeTripleIso_left]
    _ = (CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a b i.1 i.2) ≫
        (originalSixCompletedNativePairIso c i a b).hom) ≫ originalSixCompletedNativeTripleLeft c i a b d :=
      (Category.assoc _ _ _).symm
    _ = _ := by rw [← originalSixCompletedNativePairSwap_natural, Category.assoc]

theorem originalSixCompletedNativeTripleTransportRotate_cocycle :
    originalSixCompletedNativeTripleTransportRotate c i d a b ≫
      originalSixCompletedNativeTripleTransportRotate c i b d a ≫ originalSixCompletedNativeTripleTransportRotate c i a b d =
        𝟙 _ := by
  have h :
      CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K d a b c i.1 i.2) ≫
        CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K b d a c i.1 i.2) ≫
        CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2) =
      𝟙 (CommRingCat.of (secondCompletedArcTensor c (originalSixTripleSurface K a b d) i.1 i.2)) :=
    CommRingCat.hom_ext (originalSixCompletedTripleTensorRotate_cocycle K a b d c i.1 i.2)
  calc
    _ = (originalSixCompletedNativeTripleIso c i a b d).inv ≫
        (CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K d a b c i.1 i.2) ≫
          CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K b d a c i.1 i.2) ≫
          CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2)) ≫
        (originalSixCompletedNativeTripleIso c i a b d).hom := by
      simp only [originalSixCompletedNativeTripleTransportRotate, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [h, Category.id_comp, Iso.inv_hom_id]

#print axioms originalSixCompletedNativeTripleTransportRotate_natural
#print axioms originalSixCompletedNativeTripleTransportRotate_pair
#print axioms originalSixCompletedNativeTripleTransportRotate_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
