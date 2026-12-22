import D5GeoKMOriginalSixCompletedNativeTripleIsoBase
import D5GeoKMOriginalSixCompletedNativeTripleTransportRotate

/-! The checked original rotation transported to the actual native
forms also fixes the genuine completed base arrow in all 216 slots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalKMSixArcPairPrincipal HROriginalKMSixProductTriples HROriginalKMSixOldTripleCocycle
open HROriginalKMSixArcTripleMaps HROriginalKMSixCompletedTripleMaps HROriginalKMSixOldTripleRotate
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
open HigherReconstruction.D5Contact.HROriginalBaseNaturality
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (a b d : Option (Fin 5))

private theorem originalTripleTensorRotate_base :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixTripleSurface K b d a) i.1 i.2) ≫
        CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2) =
      CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixTripleSurface K a b d) i.1 i.2) :=
  CommRingCat.hom_ext (RingHom.ext (originalChart_secondArcMap_reads_completed_target c
    (originalSixTripleSurface K b d a) (originalSixTripleSurface K a b d) (originalSixTripleRotateRing K a b d)
    (originalSixTripleRotate_over_surface K a b d) i.1 i.2))

theorem originalSixCompletedNativeTripleTransportRotate_base :
    originalSixCompletedNativeTripleBaseLeg c i b d a ≫ originalSixCompletedNativeTripleTransportRotate c i a b d =
      originalSixCompletedNativeTripleBaseLeg c i a b d := by
  calc
    _ = (CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixTripleSurface K b d a) i.1 i.2) ≫
            (originalSixCompletedNativeTripleIso c i b d a).hom) ≫ originalSixCompletedNativeTripleTransportRotate c i a b d := by
        rw [originalSixCompletedNativeTripleIso_completed]
    _ = (CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixTripleSurface K b d a) i.1 i.2) ≫
             CommRingCat.ofHom (originalSixCompletedTripleTensorRotate K a b d c i.1 i.2)) ≫
          (originalSixCompletedNativeTripleIso c i a b d).hom := by
        rw [Category.assoc, originalSixCompletedNativeTripleTransportRotate_natural, Category.assoc]
    _ = _ := by rw [originalTripleTensorRotate_base, originalSixCompletedNativeTripleIso_completed]

#print axioms originalSixCompletedNativeTripleTransportRotate_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
