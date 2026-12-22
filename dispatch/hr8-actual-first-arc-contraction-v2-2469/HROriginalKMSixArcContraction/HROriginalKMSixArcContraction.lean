import HROriginalKMSixArcToOld
import HROriginalKMSixArcPairSwap
import HROriginalKMSecondChartOriginalSurface

/-! Global actual first-arc contraction map from the exact six-chart
glue. Its affine source-side maps are the proved actual wire lifts,
not chosen isomorphisms of quotient presentations. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcContraction

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcToOld
open HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalSecondSixthGlue HROriginalFirstWire
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

def originalSixArcLocalContraction (a : Option (Fin 5)) :
    arcSixChart K t a ⟶ Spec (CommRingCat.of (Surface t)) :=
  exactSpecMap (affineTargetToFirstArc t (originalSixSurfaceWhole K a) i hi)

def originalSixArcPairContraction (a b : Option (Fin 5)) :
    arcSixPair K t a b ⟶ Spec (CommRingCat.of (Surface t)) :=
  exactSpecMap (affineTargetToFirstArc t (originalSixSurfacePair K a b) i hi)

theorem originalSixArcLocalContraction_fst (a b : Option (Fin 5)) :
    arcSixF K t a b ≫ originalSixArcLocalContraction K t i hi a = originalSixArcPairContraction K t i hi a b := by
  have h : (originalSixArcPairFstMap K t a b).comp (affineTargetToFirstArc t (originalSixSurfaceWhole K a) i hi) =
      affineTargetToFirstArc t (originalSixSurfacePair K a b) i hi :=
    originalChart_firstArcMap_over_actual_target t (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
      (originalSixPairFstRing K a b).hom rfl i hi
  simp only [arcSixF, originalSixArcLocalContraction, originalSixArcPairContraction, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalSixArcPairContraction_swap (a b : Option (Fin 5)) :
    arcSixT K t a b ≫ originalSixArcPairContraction K t i hi b a = originalSixArcPairContraction K t i hi a b := by
  have h : (originalSixArcPairSwapMap K t a b).comp (affineTargetToFirstArc t (originalSixSurfacePair K b a) i hi) =
      affineTargetToFirstArc t (originalSixSurfacePair K a b) i hi :=
    originalChart_firstArcMap_over_actual_target t (originalSixSurfacePair K b a) (originalSixSurfacePair K a b)
      (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b) i hi
  simp only [arcSixT, originalSixArcPairContraction, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

def originalSixArcContraction : originalSixArcGlued K t ⟶ Spec (CommRingCat.of (Surface t)) := by
  fapply Multicoequalizer.desc
  · exact fun a => originalSixArcLocalContraction K t i hi a.down
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  change arcSixF K t a b ≫ originalSixArcLocalContraction K t i hi a =
    (arcSixT K t a b ≫ arcSixF K t b a) ≫ originalSixArcLocalContraction K t i hi b
  rw [originalSixArcLocalContraction_fst, Category.assoc, originalSixArcLocalContraction_fst, originalSixArcPairContraction_swap]

theorem originalSixArcContraction_reads (a : Option (Fin 5)) :
    originalSixArcIncl K t a ≫ originalSixArcContraction K t i hi = originalSixArcLocalContraction K t i hi a := by
  rw [originalSixArcIncl, originalSixArcContraction]
  apply Multicoequalizer.π_desc

omit [CharZero K] in
theorem originalSixArcLocalContraction_reads_disk (a : Option (Fin 5)) :
    originalSixArcLocalContraction K t i hi a ≫ exactSpecMap (affineArcFromDisk t) =
      exactSpecMap (diskToFirstArcTensor t (originalSixSurfaceWhole K a)) := by
  simp only [originalSixArcLocalContraction, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    affineTargetToFirstArc_reads_disk]

omit [CharZero K] in
theorem originalSixArcLocalContraction_reads_wire (a : Option (Fin 5)) :
    originalSixArcLocalContraction K t i hi a ≫ exactSpecMap (wireToAffineArc t i hi) =
      originalSixArcChartToOld K t a ≫ Spec.map (originalSixChartScalar K a) := by
  simp only [originalSixArcLocalContraction, originalSixArcChartToOld, exactSpecMap, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (wireToAffineArc t i hi) ≫
      CommRingCat.ofHom (affineTargetToFirstArc t (originalSixSurfaceWhole K a) i hi)) =
    Spec.map (CommRingCat.ofHom (originalSixSurfaceWhole K a) ≫
      CommRingCat.ofHom (chartToFirstArcTensor t (originalSixSurfaceWhole K a)))
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, affineTargetToFirstArc_reads_wire]

theorem originalSixArcContraction_original_square :
    originalSixArcContraction K t i hi ≫ exactSpecMap (wireToAffineArc t i hi) =
      originalSixArcToOld K t ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K := by
  apply Multicoequalizer.hom_ext
  rintro ⟨a⟩
  change originalSixArcIncl K t a ≫
      (originalSixArcContraction K t i hi ≫ exactSpecMap (wireToAffineArc t i hi)) =
    originalSixArcIncl K t a ≫ (originalSixArcToOld K t ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K)
  rw [← Category.assoc (originalSixArcIncl K t a) (originalSixArcContraction K t i hi), originalSixArcContraction_reads,
    originalSixArcLocalContraction_reads_wire, ← Category.assoc (originalSixArcIncl K t a) (originalSixArcToOld K t),
    originalSixArcToOld_reads, originalSixChartRing_actual_projection, Category.assoc]

#print axioms originalSixArcContraction_reads
#print axioms originalSixArcLocalContraction_reads_disk
#print axioms originalSixArcLocalContraction_reads_wire
#print axioms originalSixArcContraction_original_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcContraction
