import D5GeoKMOriginalSixCompletedNativePairBaseReads
import D5GeoKMOriginalSixCompletedNativePairFstNatural
import D5GeoKMOriginalBaseNaturality

/-! The canonical comparison of each original completed pair
tensor and its native ring reads the exact completed base map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
open HigherReconstruction.D5Contact.HROriginalBaseNaturality

private theorem originalSixCompletedPairFst_tensor_base (a b : Option (Fin 5)) :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i.1 i.2) ≫
        CommRingCat.ofHom (originalSixCompletedPairFstMap K c a b i.1 i.2) =
      CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i.1 i.2) :=
  CommRingCat.hom_ext (RingHom.ext (originalChart_secondArcMap_reads_completed_target c
    (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl i.1 i.2))

theorem originalSixCompletedNativePairIso_completed (a b : Option (Fin 5)) :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i.1 i.2) ≫
        (originalSixCompletedNativePairIso c i a b).hom =
      originalSixCompletedNativePairBaseLeg c i a b :=
  preserveBaseViaNaturality _ _ _ _ _ _ _ _
    (originalSixCompletedPairFst_tensor_base c i a b)
    (originalSixCompletedNativeRingIso_completed c i a)
    (originalSixCompletedNativePairFst_base c i a b)
    (originalSixCompletedNativePairFst_natural c i a b)

#print axioms originalSixCompletedNativePairIso_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
