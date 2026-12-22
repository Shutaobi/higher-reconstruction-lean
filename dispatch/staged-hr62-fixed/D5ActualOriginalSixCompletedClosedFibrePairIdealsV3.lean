import D5ActualOriginalSixCompletedClosedFibreSupport
import HROriginalKMOriginalArcChartFunctorLaws

/-! The same original closed fiber ideal restricts to the actual
completed pair chart from either of its two genuine legs. This
is a ring-ideal calculation in the exact pair ring, not a
comparison of scheme fibers after changing the second leg. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5ActualCompletedChartOriginIdeal (a : Option (Fin 5)) :
    Ideal (NativeD5ActualCompletedChartRing K c i hi a) :=
  Ideal.map (nativeD5ActualCompletedChartContractionRingHom K c i hi a) (maximal c)

def nativeD5ActualCompletedPairOriginIdeal (a b : Option (Fin 5)) :
    Ideal (secondCompletedArcTensor c (originalSixSurfacePair K a b) i hi) :=
  Ideal.map (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi) (maximal c)

theorem nativeD5ActualCompletedPairOriginIdeal_fst (a b : Option (Fin 5)) :
    Ideal.map (originalSixCompletedPairFstMap K c a b i hi) (nativeD5ActualCompletedChartOriginIdeal K c i hi a) =
      nativeD5ActualCompletedPairOriginIdeal K c i hi a b := by
  have h : (originalSixCompletedPairFstMap K c a b i hi).comp
      (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi) =
      completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi :=
    RingHom.ext (originalChart_secondArcMap_reads_completed_target c (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
      (originalSixPairFstRing K a b).hom rfl i hi)
  change Ideal.map (originalSixCompletedPairFstMap K c a b i hi)
      (Ideal.map (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi) (maximal c)) = _
  rw [Ideal.map_map, h]

theorem nativeD5ActualCompletedPairOriginIdeal_swap (a b : Option (Fin 5)) :
    Ideal.map (originalSixCompletedPairSwapMap K c a b i hi) (nativeD5ActualCompletedPairOriginIdeal K c i hi b a) =
      nativeD5ActualCompletedPairOriginIdeal K c i hi a b := by
  have h : (originalSixCompletedPairSwapMap K c a b i hi).comp
      (completedTargetToSecondArcTensor c (originalSixSurfacePair K b a) i hi) =
      completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi :=
    RingHom.ext (originalChart_secondArcMap_reads_completed_target c (originalSixSurfacePair K b a) (originalSixSurfacePair K a b)
      (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b) i hi)
  change Ideal.map (originalSixCompletedPairSwapMap K c a b i hi)
      (Ideal.map (completedTargetToSecondArcTensor c (originalSixSurfacePair K b a) i hi) (maximal c)) = _
  rw [Ideal.map_map, h]

theorem nativeD5ActualCompletedPairOriginIdeal_snd (a b : Option (Fin 5)) :
    Ideal.map ((originalSixCompletedPairSwapMap K c a b i hi).comp (originalSixCompletedPairFstMap K c b a i hi))
      (nativeD5ActualCompletedChartOriginIdeal K c i hi b) = nativeD5ActualCompletedPairOriginIdeal K c i hi a b := by
  rw [← Ideal.map_map, nativeD5ActualCompletedPairOriginIdeal_fst, nativeD5ActualCompletedPairOriginIdeal_swap]

#print axioms nativeD5ActualCompletedPairOriginIdeal_fst
#print axioms nativeD5ActualCompletedPairOriginIdeal_swap
#print axioms nativeD5ActualCompletedPairOriginIdeal_snd
end HigherReconstruction.D5ActualAffine
end
