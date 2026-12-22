import D5ActualOriginalCompletedOrderedAtlas
import HROriginalKMSixCompletedContraction
import HROriginalKMOriginalArcTensorPushouts
import D5ActualOuterRingSquareOfExactSpecMaps

/-! Original `Surface(c)` to its literal completion on each actually
inherited completed open. The maps are the exact contractions, not
arbitrary choices of section rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcGlued HROriginalKMSixArcContraction HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5CompletedSixOuterRingSquare (a : Fin 6) :
    letI := completedOriginalTargetAlgebra c
    NativeActualOuterRingSquare (originalSixCompletedToArc K c i hi) (nativeD5ArcSixOrderedAtlas K c a)
      (nativeActualContractionGammaHom (originalSixArcContraction K c i hi))
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) := by
  letI := completedOriginalTargetAlgebra c
  let b := nativeD5SixChartIndex a
  let q := originalSixSurfaceWhole K b
  letI := originalSixArcIncl_open K c b
  letI := originalSixCompletedIncl_open K c i hi b
  exact NativeActualOuterRingSquare.ofExactSpecMaps
    (originalSixCompletedToArc K c i hi)
    (originalSixArcContraction K c i hi) (originalSixCompletedContraction K c i hi)
    (originalSixArcIncl K c b) (originalSixCompletedIncl K c i hi b)
    (CommRingCat.ofHom (affineTargetToFirstArc c q i hi))
    (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi))
    (CommRingCat.ofHom (firstArcToSecondArcTensor c q i hi))
    (originalChart_completion_ring_pushout c q i hi)
    (originalSixArcContraction_reads K c i hi b)
    (originalSixCompletedContraction_reads K c i hi b)
    (originalSixCompletedToArc_reads K c i hi b)
    (nativeD5CompletedSixOrderedAtlas_inverse K c i hi a).symm

#print axioms nativeD5CompletedSixOuterRingSquare
end HigherReconstruction.D5ActualAffine
end
