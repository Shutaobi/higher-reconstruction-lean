import D5ActualOriginalCompletedOrderedAtlas
import HROriginalKMSixCompletedContraction
import HROriginalKMOriginalArcTensorPushouts
import D5ActualOuterRingSquareOnFiniteFaces
import D5ActualInverseSixPrincipalPairPreimages

/-! Original `Surface(c)` to its literal completion on each nonempty
finite face of the actual inverse affine cover. The maps are the exact contractions, not
arbitrary choices of section rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixArcGlued HROriginalKMSixArcContraction HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5CompletedSixFiniteOuterRingSquare (s : Finset (Fin 6)) (hs : s.Nonempty) :
    letI := completedOriginalTargetAlgebra c
    NativeActualOuterRingSquare (originalSixCompletedToArc K c i hi) (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s)
      (nativeActualContractionGammaHom (originalSixArcContraction K c i hi))
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) := by
  letI := completedOriginalTargetAlgebra c
  let a : Fin 6 := Classical.choose hs
  have ha : a ∈ s := Classical.choose_spec hs
  let b := nativeD5SixChartIndex a
  let q := originalSixSurfaceWhole K b
  letI := originalSixArcIncl_open K c b
  letI := originalSixCompletedIncl_open K c i hi b
  refine NativeActualOuterRingSquare.ofExactSpecMapsFiniteIntersection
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
    (nativeD5ArcSixOrderedAtlas K c) s ha rfl
    (fun x => originalSixArcPairFstDen K c b (nativeD5SixChartIndex x))
    (fun x _ => nativeD5ArcSixPair_preimage K c a x) ?_
  intro x _
  have hOpen : originalSixCompletedToArc K c i hi ⁻¹ᵁ nativeD5ArcSixOrderedAtlas K c x =
      nativeD5CompletedSixOrderedAtlas K c i hi x := (nativeD5CompletedSixOrderedAtlas_inverse K c i hi x).symm
  exact (congrArg (fun V => originalSixCompletedIncl K c i hi b ⁻¹ᵁ V) hOpen).trans
    (nativeD5CompletedSixPair_preimage K c i hi a x)

#print axioms nativeD5CompletedSixFiniteOuterRingSquare
end HigherReconstruction.D5ActualAffine
end
