import HROriginalKMSixArcToOld
import HROriginalKMOriginalCartanBase

/-! The first arc family has its actual disk projection before choosing
a presentation of the affine arc contraction target.  All six charts
truncate neither the arc nor its own marked Cartan parameter map. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcToDisk

open GenericDoubleRoot Weyl Singular 
open HROriginalKMSixArcToOld HROriginalKMSixArcGlueTriple HROriginalKMSixArcGlued
open HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap HROriginalKMSixPairSwapRing
open HROriginalKMSixChartSurfaceRingDiagram HROriginalSecondSixthGlue HROriginalFirstWire
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMOriginalArcTensorPushouts HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K)

def originalSixToCartan : literalSixChartScheme K ⟶ Spec (CommRingCat.of (OriginalParameters K)) :=
  literalSixChartToFirst K ≫ firstWireToCartan K

def originalSixDiskToCartan : Spec (CommRingCat.of (Base K)) ⟶ Spec (CommRingCat.of (OriginalParameters K)) :=
  exactSpecMap (parameter t)

def originalSixArcChartToDisk (a : Option (Fin 5)) : arcSixChart K t a ⟶ Spec (CommRingCat.of (Base K)) :=
  exactSpecMap (diskToFirstArcTensor t (originalSixSurfaceWhole K a))

def originalSixArcPairToDisk (a b : Option (Fin 5)) : arcSixPair K t a b ⟶ Spec (CommRingCat.of (Base K)) :=
  exactSpecMap (diskToFirstArcTensor t (originalSixSurfacePair K a b))

theorem originalSixChartToCartan_reads (a : Option (Fin 5)) :
    originalSixChartOpen K a ≫ originalSixToCartan K =
      exactSpecMap ((originalSixSurfaceWhole K a).comp (originalBToSurface K)) := by
  calc
    _ = (originalSixChartOpen K a ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K) ≫
        exactSpecMap (originalBToSurface K) := by
      simp only [originalSixToCartan, firstWireToCartan, exactSpecMap, Category.assoc]
    _ = _ := by
      rw [← originalSixChartRing_actual_projection]
      exact (Spec.map_comp (CommRingCat.ofHom (originalBToSurface K)) (originalSixChartScalar K a)).symm

private theorem arcSixF_reads_disk (a b : Option (Fin 5)) :
    arcSixF K t a b ≫ originalSixArcChartToDisk K t a = originalSixArcPairToDisk K t a b := by
  have h : (originalSixArcPairFstMap K t a b).comp (diskToFirstArcTensor t (originalSixSurfaceWhole K a)) =
      diskToFirstArcTensor t (originalSixSurfacePair K a b) :=
    RingHom.ext (originalChart_firstArcMap_reads_base t (originalSixSurfaceWhole K a)
      (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl)
  simp only [arcSixF, originalSixArcChartToDisk, originalSixArcPairToDisk, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

private theorem arcSixT_reads_disk (a b : Option (Fin 5)) :
    arcSixT K t a b ≫ originalSixArcPairToDisk K t b a = originalSixArcPairToDisk K t a b := by
  have h : (originalSixArcPairSwapMap K t a b).comp (diskToFirstArcTensor t (originalSixSurfacePair K b a)) =
      diskToFirstArcTensor t (originalSixSurfacePair K a b) :=
    RingHom.ext (originalChart_firstArcMap_reads_base t (originalSixSurfacePair K b a)
      (originalSixSurfacePair K a b) (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b))
  simp only [arcSixT, originalSixArcPairToDisk, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

def originalSixArcToDisk : originalSixArcGlued K t ⟶ Spec (CommRingCat.of (Base K)) := by
  fapply Multicoequalizer.desc
  · exact fun a => originalSixArcChartToDisk K t a.down
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  change arcSixF K t a b ≫ originalSixArcChartToDisk K t a =
    (arcSixT K t a b ≫ arcSixF K t b a) ≫ originalSixArcChartToDisk K t b
  rw [arcSixF_reads_disk, Category.assoc, arcSixF_reads_disk, arcSixT_reads_disk]

theorem originalSixArcToDisk_reads (a : Option (Fin 5)) :
    originalSixArcIncl K t a ≫ originalSixArcToDisk K t = originalSixArcChartToDisk K t a := by
  rw [originalSixArcIncl, originalSixArcToDisk]
  apply Multicoequalizer.π_desc

omit [CharZero K] in
private theorem originalSixArcToDisk_local_square (a : Option (Fin 5)) :
    originalSixArcChartToOld K t a ≫ exactSpecMap ((originalSixSurfaceWhole K a).comp (originalBToSurface K)) =
      originalSixArcChartToDisk K t a ≫ originalSixDiskToCartan K t := by
  have h := (originalChart_arc_ring_pushout t (originalSixSurfaceWhole K a)).w.symm
  simpa only [originalSixArcChartToOld, originalSixArcChartToDisk, originalSixDiskToCartan, exactSpecMap,
    ← Spec.map_comp] using congrArg (fun z => Spec.map z) h

theorem originalSixArcToDisk_original_square :
    originalSixArcToOld K t ≫ originalSixToCartan K = originalSixArcToDisk K t ≫ originalSixDiskToCartan K t := by
  apply Multicoequalizer.hom_ext
  rintro ⟨a⟩
  change originalSixArcIncl K t a ≫ (originalSixArcToOld K t ≫ originalSixToCartan K) =
    originalSixArcIncl K t a ≫ (originalSixArcToDisk K t ≫ originalSixDiskToCartan K t)
  rw [← Category.assoc (originalSixArcIncl K t a) (originalSixArcToOld K t), originalSixArcToOld_reads,
    Category.assoc, originalSixChartToCartan_reads,
    ← Category.assoc (originalSixArcIncl K t a) (originalSixArcToDisk K t), originalSixArcToDisk_reads]
  exact originalSixArcToDisk_local_square K t a

#print axioms originalSixChartToCartan_reads
#print axioms originalSixArcToDisk_reads
#print axioms originalSixArcToDisk_original_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcToDisk
