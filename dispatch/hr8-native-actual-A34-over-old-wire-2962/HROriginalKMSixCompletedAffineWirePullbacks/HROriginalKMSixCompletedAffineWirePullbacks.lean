import HROriginalKMOriginalCompletedChartPushoutOverWire
import HROriginalKMNativeSpecPushout
import HROriginalKMSixCompletedContraction
import HROriginalKMSixArcToOld

/-! The native affine universal property of the actual ordered pair and
whole chart objects over the original wire and completed affine target.
Their map to the old pair is the actual composite already used in the
global gluing. No explicit isomorphism with a switched ring is used. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedAffineWirePullbacks

open GenericDoubleRoot
open HROriginalKMNativeSpecPushout HROriginalKMPrincipalRingScheme
open HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

def completedSixChartToOld (a : Option (Fin 5)) : completedSixChart K c i hi a ⟶ Spec (originalSixChartRing K a) :=
  originalSixCompletedChartToArc K c i hi a ≫ originalSixArcChartToOld K c a

def completedSixPairToOld (a b : Option (Fin 5)) :
    completedSixPair K c i hi a b ⟶ Spec (originalSixPairRing K a b) :=
  originalSixCompletedPairToArc K c i hi a b ≫ originalSixArcPairToOld K c a b

theorem completedSixChart_overWire_isPullback (a : Option (Fin 5)) :
    IsPullback (originalSixCompletedLocalContraction K c i hi a) (completedSixChartToOld K c i hi a)
      (exactSpecMap (wireToActualCompletedTarget c i hi)) (Spec.map (originalSixChartScalar K a)) := by
  have ho :
      completedSixChartToOld K c i hi a =
        exactSpecMap (originalChartReadIntoCompletion c (originalSixSurfaceWhole K a) i hi) := by
    simp only [completedSixChartToOld, originalSixCompletedChartToArc, originalSixArcChartToOld,
      originalChartReadIntoCompletion, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [ho]
  exact nativeSpec_of_ring_pushout (originalChart_completed_overWire_isPushout c (originalSixSurfaceWhole K a) i hi)

theorem completedSixPair_overWire_isPullback (a b : Option (Fin 5)) :
    IsPullback (originalSixCompletedPairContraction K c i hi a b) (completedSixPairToOld K c i hi a b)
      (exactSpecMap (wireToActualCompletedTarget c i hi))
      (Spec.map (originalSixPairFstRing K a b) ≫ Spec.map (originalSixChartScalar K a)) := by
  have ho :
      completedSixPairToOld K c i hi a b =
        exactSpecMap (originalChartReadIntoCompletion c (originalSixSurfacePair K a b) i hi) := by
    simp only [completedSixPairToOld, originalSixCompletedPairToArc, originalSixArcPairToOld,
      originalChartReadIntoCompletion, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [ho]
  simp only [← Spec.map_comp]
  exact nativeSpec_of_ring_pushout (originalChart_completed_overWire_isPushout c (originalSixSurfacePair K a b) i hi)

theorem completedSixPairToOld_fst (a b : Option (Fin 5)) :
    completedSixF K c i hi a b ≫ completedSixChartToOld K c i hi a =
      completedSixPairToOld K c i hi a b ≫ Spec.map (originalSixPairFstRing K a b) := by
  rw [completedSixChartToOld, ← Category.assoc, (originalSixCompletedPairToArc_first K c i hi a b).w,
    Category.assoc, (originalSixArcPairToOld_first K c a b).w, completedSixPairToOld, Category.assoc]

theorem completedSixPairToOld_swap (a b : Option (Fin 5)) :
    completedSixT K c i hi a b ≫ completedSixPairToOld K c i hi b a =
      completedSixPairToOld K c i hi a b ≫ Spec.map (HROriginalKMSixPairSwapRing.originalSixPairSwapRing K a b) := by
  rw [completedSixPairToOld, ← Category.assoc, originalSixCompletedPairToArc_swap, Category.assoc,
    originalSixArcPairToOld_swap, completedSixPairToOld, Category.assoc]

#print axioms completedSixChart_overWire_isPullback
#print axioms completedSixPair_overWire_isPullback
#print axioms completedSixPairToOld_fst
#print axioms completedSixPairToOld_swap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedAffineWirePullbacks
