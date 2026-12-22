import HROriginalKMOriginalCompletedChartPushoutOverWire
import HROriginalKMOriginalArcChartFunctor

/-! For a fixed actual wire chart morphism the two completed chart
objects are related by the same successive tensor maps. The small
relative square is obtained by canceling the actual completed base
pushout, not by introducing identifications of underlying ring types. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedRelativeChartPushout

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K E F : Type u} [Field K] [CharZero K] [CommRing E] [CommRing F]
variable (c : K)
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* F)
variable (a : E →+* F) (ha : a.comp q = q')
variable (i : K) (hi : i ^ 2 = -1)

theorem originalCompletedChartMap_reads_original (x : E) :
    originalChart_secondArcMap c q q' a ha i hi (originalChartReadIntoCompletion c q i hi x) =
      originalChartReadIntoCompletion c q' i hi (a x) := by
  change originalChart_secondArcMap c q q' a ha i hi
      (firstArcToSecondArcTensor c q i hi (chartToFirstArcTensor c q x)) =
    firstArcToSecondArcTensor c q' i hi (chartToFirstArcTensor c q' (a x))
  rw [originalChart_secondArcMap_reads_first_chart, originalChart_firstArcMap_reads_chart]

theorem originalCompletedRelativeChart_isPushout :
    IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom (originalChartReadIntoCompletion c q i hi))
      (CommRingCat.ofHom (originalChartReadIntoCompletion c q' i hi))
      (CommRingCat.ofHom (originalChart_secondArcMap c q q' a ha i hi)) := by
  have outer :
      IsPushout (CommRingCat.ofHom q ≫ CommRingCat.ofHom a)
        (CommRingCat.ofHom (wireToActualCompletedTarget c i hi))
        (CommRingCat.ofHom (originalChartReadIntoCompletion c q' i hi))
        (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi) ≫
          CommRingCat.ofHom (originalChart_secondArcMap c q q' a ha i hi)) := by
    have hr : (originalChart_secondArcMap c q q' a ha i hi).comp (completedTargetToSecondArcTensor c q i hi) =
        completedTargetToSecondArcTensor c q' i hi :=
      RingHom.ext (originalChart_secondArcMap_reads_completed_target c q q' a ha i hi)
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ha, hr]
    exact originalChart_completed_overWire_isPushout c q' i hi
  have square : CommRingCat.ofHom a ≫ CommRingCat.ofHom (originalChartReadIntoCompletion c q' i hi) =
      CommRingCat.ofHom (originalChartReadIntoCompletion c q i hi) ≫
        CommRingCat.ofHom (originalChart_secondArcMap c q q' a ha i hi) := by
    apply CommRingCat.hom_ext
    exact (RingHom.ext (originalCompletedChartMap_reads_original c q q' a ha i hi)).symm
  exact IsPushout.of_left outer square (originalChart_completed_overWire_isPushout c q i hi)

#print axioms originalCompletedChartMap_reads_original
#print axioms originalCompletedRelativeChart_isPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedRelativeChartPushout
