import HROriginalKMIndependentOldRawTwoBaseChanges
import HROriginalKMSixCompletedInverseAtlas
import HROriginalKMSixArcInverseAtlas
import HROriginalKMSixCompletedAffineWirePullbacks
import HROriginalKMPullbackTransportInv

/-! Every actual completed whole chart and every ordered pair is
a native pullback of its exact old map into the separate 32-chart
old model. This records the morphisms and the universal property,
not just preimages of opens; it does not use the named native
VChart comparison. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMCompletedAffineOverIndependentOld

open HROriginalKMIndependentOldRawAtlas HROriginalKMPullbackTransportInv
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedInverseAtlas
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcInverseAtlas
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedAffineWirePullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

def completedSixToIndependentOld : originalSixCompletedGlued K c i hi ⟶ independentOldRawScheme K :=
  originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom

def originalSixChartIntoIndependentOld (a : Option (Fin 5)) :
    Spec (originalSixChartRing K a) ⟶ independentOldRawScheme K :=
  originalSixChartOpen K a ≫ (nativeToIndependentOldRawIso K).hom

theorem completedSixChart_overIndependentOld (a : Option (Fin 5)) :
    IsPullback (originalSixCompletedIncl K c i hi a) (completedSixChartToOld K c i hi a)
      (completedSixToIndependentOld K c i hi) (originalSixChartIntoIndependentOld K a) := by
  have h := ((originalSixCompletedInverseAtlas_isPullback K c i hi a).flip.paste_horiz
    (originalSixArcInverseAtlas_isPullback K c a).flip).flip
  refine pullback_transport_from_inverse h (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (nativeToIndependentOldRawIso K).symm ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, completedSixChartToOld]
  · simp only [Iso.refl_hom, Category.id_comp, completedSixToIndependentOld, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, originalSixChartIntoIndependentOld, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem completedSixPairFirst_overIndependentOld (a b : Option (Fin 5)) :
    IsPullback (completedSixF K c i hi a b ≫ originalSixCompletedIncl K c i hi a)
      (completedSixPairToOld K c i hi a b) (completedSixToIndependentOld K c i hi)
      (Spec.map (originalSixPairFstRing K a b) ≫ originalSixChartIntoIndependentOld K a) := by
  have h : IsPullback (completedSixF K c i hi a b) (completedSixPairToOld K c i hi a b)
      (completedSixChartToOld K c i hi a) (Spec.map (originalSixPairFstRing K a b)) :=
    (((originalSixCompletedPairToArc_first K c i hi a b).flip.paste_horiz
      (originalSixArcPairToOld_first K c a b).flip).flip)
  exact h.paste_horiz (completedSixChart_overIndependentOld K c i hi a)

theorem completedSixOrderedPairOld_gluing (a b : Option (Fin 5)) :
    Spec.map (originalSixPairFstRing K a b) ≫ originalSixChartIntoIndependentOld K a =
      Spec.map (originalSixPairSndRing K a b) ≫ originalSixChartIntoIndependentOld K b := by
  rw [originalSixChartIntoIndependentOld, originalSixChartIntoIndependentOld,
    ← Category.assoc, ← Category.assoc, (originalSixPairRing_native_pullback K a b).w]

theorem completedSixPairSecond_readsIndependentOld (a b : Option (Fin 5)) :
    (completedSixT K c i hi a b ≫ completedSixF K c i hi b a) ≫
        originalSixCompletedIncl K c i hi b ≫ completedSixToIndependentOld K c i hi =
      completedSixPairToOld K c i hi a b ≫
        Spec.map (originalSixPairSndRing K a b) ≫ originalSixChartIntoIndependentOld K b := by
  calc
    _ = ((completedSixT K c i hi a b ≫ completedSixF K c i hi b a) ≫
        originalSixCompletedIncl K c i hi b) ≫ completedSixToIndependentOld K c i hi :=
      (Category.assoc _ _ _).symm
    _ = (completedSixF K c i hi a b ≫ originalSixCompletedIncl K c i hi a) ≫
        completedSixToIndependentOld K c i hi := by rw [← (originalSixCompletedPairPullbackInGlued K c i hi a b).w]
    _ = completedSixPairToOld K c i hi a b ≫
        (Spec.map (originalSixPairFstRing K a b) ≫ originalSixChartIntoIndependentOld K a) :=
      (completedSixPairFirst_overIndependentOld K c i hi a b).w
    _ = _ := by rw [completedSixOrderedPairOld_gluing K a b]

#print axioms completedSixChart_overIndependentOld
#print axioms completedSixPairFirst_overIndependentOld
#print axioms completedSixOrderedPairOld_gluing
#print axioms completedSixPairSecond_readsIndependentOld

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMCompletedAffineOverIndependentOld
