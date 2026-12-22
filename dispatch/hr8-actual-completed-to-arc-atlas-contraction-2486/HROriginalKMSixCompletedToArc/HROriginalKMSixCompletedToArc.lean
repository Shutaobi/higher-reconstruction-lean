import HROriginalKMSixCompletedGlued
import HROriginalKMSixCompletedPairNative
import HROriginalKMSixArcGlued

/-! Descend the actual completed chart maps to the first-arc glued
scheme, preserving the two original ordered overlap projections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedToArc

open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedPairNative
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

def originalSixCompletedChartToArc (a : Option (Fin 5)) :
    completedSixChart K t i hi a ⟶ arcSixChart K t a :=
  exactSpecMap (firstArcToSecondArcTensor t (originalSixSurfaceWhole K a) i hi)

def originalSixCompletedPairToArc (a b : Option (Fin 5)) :
    completedSixPair K t i hi a b ⟶ arcSixPair K t a b :=
  exactSpecMap (firstArcToSecondArcTensor t (originalSixSurfacePair K a b) i hi)

theorem originalSixCompletedPairToArc_first (a b : Option (Fin 5)) :
    IsPullback (completedSixF K t i hi a b) (originalSixCompletedPairToArc K t i hi a b)
      (originalSixCompletedChartToArc K t i hi a) (arcSixF K t a b) :=
  originalSixCompletedPairFstPullback K t a b i hi

theorem originalSixCompletedPairToArc_swap (a b : Option (Fin 5)) :
    completedSixT K t i hi a b ≫ originalSixCompletedPairToArc K t i hi b a =
      originalSixCompletedPairToArc K t i hi a b ≫ arcSixT K t a b := by
  simp only [completedSixT, originalSixCompletedPairToArc, arcSixT, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, originalSixCompletedPairSwapMap_natural]

theorem originalSixCompletedPairToArc_snd (a b : Option (Fin 5)) :
    (completedSixT K t i hi a b ≫ completedSixF K t i hi b a) ≫ originalSixCompletedChartToArc K t i hi b =
      originalSixCompletedPairToArc K t i hi a b ≫ (arcSixT K t a b ≫ arcSixF K t b a) := by
  rw [Category.assoc, (originalSixCompletedPairToArc_first K t i hi b a).w, ← Category.assoc,
    originalSixCompletedPairToArc_swap, Category.assoc]

theorem originalSixCompletedToArc_on_pair (a b : Option (Fin 5)) :
    completedSixF K t i hi a b ≫ originalSixCompletedChartToArc K t i hi a ≫ originalSixArcIncl K t a =
      (completedSixT K t i hi a b ≫ completedSixF K t i hi b a) ≫
        originalSixCompletedChartToArc K t i hi b ≫ originalSixArcIncl K t b := by
  rw [← Category.assoc, ← Category.assoc, (originalSixCompletedPairToArc_first K t i hi a b).w,
    originalSixCompletedPairToArc_snd, Category.assoc, Category.assoc, (originalSixArcPairPullbackInGlued K t a b).w]

def originalSixCompletedToArc : originalSixCompletedGlued K t i hi ⟶ originalSixArcGlued K t := by
  fapply Multicoequalizer.desc
  · exact fun a => originalSixCompletedChartToArc K t i hi a.down ≫ originalSixArcIncl K t a.down
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  exact originalSixCompletedToArc_on_pair K t i hi a b

theorem originalSixCompletedToArc_reads (a : Option (Fin 5)) :
    originalSixCompletedIncl K t i hi a ≫ originalSixCompletedToArc K t i hi =
      originalSixCompletedChartToArc K t i hi a ≫ originalSixArcIncl K t a := by
  rw [originalSixCompletedIncl, originalSixCompletedToArc]
  apply Multicoequalizer.π_desc

#print axioms originalSixCompletedPairToArc_first
#print axioms originalSixCompletedPairToArc_swap
#print axioms originalSixCompletedPairToArc_snd
#print axioms originalSixCompletedToArc_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedToArc
