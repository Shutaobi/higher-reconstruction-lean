import HROriginalKMSixArcGlued
import HROriginalKMSixArcPairNative

/-! Glue the actual first arc charts' maps back to the fixed original
six-chart scheme. The maps agree on the ordered pairs by their
actual Spec squares, including their old orientation involution. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcToOld

open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcPairNative
open HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap HROriginalKMSixPairSwapRing HROriginalKMSixChartSurfaceRingDiagram
open HROriginalSecondSixthGlue HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K)

def originalSixArcChartToOld (a : Option (Fin 5)) :
    arcSixChart K t a ⟶ Spec (originalSixChartRing K a) :=
  exactSpecMap (chartToFirstArcTensor t (originalSixSurfaceWhole K a))

def originalSixArcPairToOld (a b : Option (Fin 5)) :
    arcSixPair K t a b ⟶ Spec (originalSixPairRing K a b) :=
  exactSpecMap (chartToFirstArcTensor t (originalSixSurfacePair K a b))

theorem originalSixArcPairToOld_first (a b : Option (Fin 5)) :
    IsPullback (arcSixF K t a b) (originalSixArcPairToOld K t a b) (originalSixArcChartToOld K t a)
      (Spec.map (originalSixPairFstRing K a b)) :=
  originalSixArcPairFstPullback K t a b

theorem originalSixArcPairToOld_swap (a b : Option (Fin 5)) :
    arcSixT K t a b ≫ originalSixArcPairToOld K t b a =
      originalSixArcPairToOld K t a b ≫ Spec.map (originalSixPairSwapRing K a b) := by
  simp only [arcSixT, originalSixArcPairToOld, exactSpecMap, ← Spec.map_comp]
  change Spec.map
      (CommRingCat.ofHom (chartToFirstArcTensor t (originalSixSurfacePair K b a)) ≫
        CommRingCat.ofHom (originalSixArcPairSwapMap K t a b)) =
    Spec.map
      (CommRingCat.ofHom (originalSixPairSwapRing K a b).hom ≫
        CommRingCat.ofHom (chartToFirstArcTensor t (originalSixSurfacePair K a b)))
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, originalSixArcPairSwapMap_natural]

theorem originalSixArcPairToOld_snd (a b : Option (Fin 5)) :
    (arcSixT K t a b ≫ arcSixF K t b a) ≫ originalSixArcChartToOld K t b =
      originalSixArcPairToOld K t a b ≫ Spec.map (originalSixPairSndRing K a b) := by
  rw [Category.assoc, (originalSixArcPairToOld_first K t b a).w, ← Category.assoc,
    originalSixArcPairToOld_swap, Category.assoc, ← Spec.map_comp, originalSixPairSwapRing_reads_snd]

theorem originalSixArcToOld_on_pair (a b : Option (Fin 5)) :
    arcSixF K t a b ≫ originalSixArcChartToOld K t a ≫ originalSixChartOpen K a =
      (arcSixT K t a b ≫ arcSixF K t b a) ≫ originalSixArcChartToOld K t b ≫ originalSixChartOpen K b := by
  rw [← Category.assoc, ← Category.assoc, (originalSixArcPairToOld_first K t a b).w,
    originalSixArcPairToOld_snd, Category.assoc, Category.assoc, (originalSixPairRing_native_pullback K a b).w]

def originalSixArcToOld : originalSixArcGlued K t ⟶ literalSixChartScheme K := by
  fapply Multicoequalizer.desc
  · exact fun a => originalSixArcChartToOld K t a.down ≫ originalSixChartOpen K a.down
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  exact originalSixArcToOld_on_pair K t a b

theorem originalSixArcToOld_reads (a : Option (Fin 5)) :
    originalSixArcIncl K t a ≫ originalSixArcToOld K t = originalSixArcChartToOld K t a ≫ originalSixChartOpen K a := by
  rw [originalSixArcIncl, originalSixArcToOld]
  apply Multicoequalizer.π_desc

#print axioms originalSixArcPairToOld_first
#print axioms originalSixArcPairToOld_swap
#print axioms originalSixArcPairToOld_snd
#print axioms originalSixArcToOld_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcToOld
