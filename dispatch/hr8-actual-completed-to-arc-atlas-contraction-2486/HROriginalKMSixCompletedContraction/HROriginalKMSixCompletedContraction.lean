import HROriginalKMSixCompletedToArc
import HROriginalKMSixArcContraction

/-! Actual global contraction of the glued completed charts to the
completion of the affine contraction target. The old arc contraction
is recovered along the exact given completion map, not the disk. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedContraction

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedToArc
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixArcContraction HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap HROriginalKMSixPairSwapRing
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

def originalSixCompletedLocalContraction (a : Option (Fin 5)) :
    completedSixChart K t i hi a ⟶ Spec (CommRingCat.of (Local.BaseRing t)) :=
  exactSpecMap (completedTargetToSecondArcTensor t (originalSixSurfaceWhole K a) i hi)

def originalSixCompletedPairContraction (a b : Option (Fin 5)) :
    completedSixPair K t i hi a b ⟶ Spec (CommRingCat.of (Local.BaseRing t)) :=
  exactSpecMap (completedTargetToSecondArcTensor t (originalSixSurfacePair K a b) i hi)

theorem originalSixCompletedLocalContraction_fst (a b : Option (Fin 5)) :
    completedSixF K t i hi a b ≫ originalSixCompletedLocalContraction K t i hi a =
      originalSixCompletedPairContraction K t i hi a b := by
  have h : (originalSixCompletedPairFstMap K t a b i hi).comp
      (completedTargetToSecondArcTensor t (originalSixSurfaceWhole K a) i hi) =
      completedTargetToSecondArcTensor t (originalSixSurfacePair K a b) i hi :=
    RingHom.ext (originalChart_secondArcMap_reads_completed_target t (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
      (originalSixPairFstRing K a b).hom rfl i hi)
  simp only [completedSixF, originalSixCompletedLocalContraction, originalSixCompletedPairContraction, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalSixCompletedPairContraction_swap (a b : Option (Fin 5)) :
    completedSixT K t i hi a b ≫ originalSixCompletedPairContraction K t i hi b a =
      originalSixCompletedPairContraction K t i hi a b := by
  have h : (originalSixCompletedPairSwapMap K t a b i hi).comp
      (completedTargetToSecondArcTensor t (originalSixSurfacePair K b a) i hi) =
      completedTargetToSecondArcTensor t (originalSixSurfacePair K a b) i hi :=
    RingHom.ext (originalChart_secondArcMap_reads_completed_target t (originalSixSurfacePair K b a) (originalSixSurfacePair K a b)
      (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b) i hi)
  simp only [completedSixT, originalSixCompletedPairContraction, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

def originalSixCompletedContraction : originalSixCompletedGlued K t i hi ⟶ Spec (CommRingCat.of (Local.BaseRing t)) := by
  fapply Multicoequalizer.desc
  · exact fun a => originalSixCompletedLocalContraction K t i hi a.down
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  change completedSixF K t i hi a b ≫ originalSixCompletedLocalContraction K t i hi a =
    (completedSixT K t i hi a b ≫ completedSixF K t i hi b a) ≫ originalSixCompletedLocalContraction K t i hi b
  rw [originalSixCompletedLocalContraction_fst, Category.assoc, originalSixCompletedLocalContraction_fst,
    originalSixCompletedPairContraction_swap]

theorem originalSixCompletedContraction_reads (a : Option (Fin 5)) :
    originalSixCompletedIncl K t i hi a ≫ originalSixCompletedContraction K t i hi =
      originalSixCompletedLocalContraction K t i hi a := by
  rw [originalSixCompletedIncl, originalSixCompletedContraction]
  apply Multicoequalizer.π_desc

theorem originalSixCompletedLocalContraction_reads_arc (a : Option (Fin 5)) :
    originalSixCompletedLocalContraction K t i hi a ≫ exactSpecMap (morphism t) =
      originalSixCompletedChartToArc K t i hi a ≫ originalSixArcLocalContraction K t i hi a := by
  simp only [originalSixCompletedLocalContraction, originalSixCompletedChartToArc, originalSixArcLocalContraction,
    exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, completedTargetAndChart_agree]

theorem originalSixCompletedContraction_original_square :
    originalSixCompletedContraction K t i hi ≫ exactSpecMap (morphism t) =
      originalSixCompletedToArc K t i hi ≫ originalSixArcContraction K t i hi := by
  apply Multicoequalizer.hom_ext
  rintro ⟨a⟩
  change originalSixCompletedIncl K t i hi a ≫
      (originalSixCompletedContraction K t i hi ≫ exactSpecMap (morphism t)) =
    originalSixCompletedIncl K t i hi a ≫ (originalSixCompletedToArc K t i hi ≫ originalSixArcContraction K t i hi)
  rw [← Category.assoc, originalSixCompletedContraction_reads, originalSixCompletedLocalContraction_reads_arc,
    ← Category.assoc, originalSixCompletedToArc_reads, Category.assoc, originalSixArcContraction_reads]

#print axioms originalSixCompletedContraction_reads
#print axioms originalSixCompletedLocalContraction_reads_arc
#print axioms originalSixCompletedContraction_original_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedContraction
