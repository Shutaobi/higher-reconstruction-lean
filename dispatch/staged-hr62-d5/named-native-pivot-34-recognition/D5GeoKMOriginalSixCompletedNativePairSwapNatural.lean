import D5GeoKMOriginalSixCompletedNativePairSwap
import D5GeoKMOriginalSixCompletedNativePairTensorIso
import D5GeoKMOriginalSixCompletedNativePairPushouts
import HROriginalKMSixCompletedPairSwap

/-! The canonical original completed tensor/native overlap comparison
commutes with the actual pair reversal and not merely with each
individual projection from a chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixPairSwapRing
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open HROriginalKMSixArcPairSwap HROriginalKMSixCompletedPairSwap
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso

private theorem originalSixCompletedNativePairIso_canonical_hom (a b : Option (Fin 5)) :
    (originalSixCompletedNativePairIso c i a b).hom =
      (originalCompletedChartCanonicalIso c (originalSixSurfacePair K a b) i.1 i.2
        (originalSixCompletedNativePairOldLeg c i a b).hom (originalSixCompletedNativePairBaseLeg c i a b).hom
        (originalSixCompletedNativePair_isPushout c i a b)).hom := by
  cases a <;> cases b <;> rfl

theorem originalSixCompletedNativePairSwap_natural (a b : Option (Fin 5)) :
    (originalSixCompletedNativePairIso c i b a).hom ≫ originalSixCompletedNativePairSwap c i a b =
      CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a b i.1 i.2) ≫
        (originalSixCompletedNativePairIso c i a b).hom := by
  rw [originalSixCompletedNativePairIso_canonical_hom, originalSixCompletedNativePairIso_canonical_hom]
  exact originalCompletedChartCanonicalIso_natural c (originalSixSurfacePair K b a) i.1 i.2
    (originalSixCompletedNativePairOldLeg c i b a).hom (originalSixCompletedNativePairBaseLeg c i b a).hom
    (originalSixCompletedNativePair_isPushout c i b a)
    (originalSixSurfacePair K a b) (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b)
    (originalSixCompletedNativePairOldLeg c i a b).hom (originalSixCompletedNativePairBaseLeg c i a b).hom
    (originalSixCompletedNativePair_isPushout c i a b) (originalSixCompletedNativePairSwap c i a b).hom
    (congrArg (fun f => f.hom) (originalSixCompletedNativePairSwap_old c i a b))
    (congrArg (fun f => f.hom) (originalSixCompletedNativePairSwap_completed c i a b))

#print axioms originalSixCompletedNativePairSwap_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
