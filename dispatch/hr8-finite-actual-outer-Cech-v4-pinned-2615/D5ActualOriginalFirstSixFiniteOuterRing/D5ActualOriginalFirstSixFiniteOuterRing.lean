import D5ActualOriginalSixSpecChartScalars
import D5ActualOriginalFirstOrderedAtlas
import D5ActualOuterRingSquareOnFiniteFaces
import D5ActualOriginalSixPrincipalPairPreimages
import D5ActualInverseSixPrincipalPairPreimages

/-! Cartan to disk on every nonempty finite face of the same actual first-arc affine cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalCartanBase HROriginalKMSixChartActualPrincipalRings
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5FirstArcSixFiniteOuterRingSquare (s : Finset (Fin 6)) (hs : s.Nonempty) :
    letI := originalWireArcDiskAlgebra c
    NativeActualOuterRingSquare (originalSixArcToOld K c) (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
      (nativeActualContractionGammaHom (nativeD5SixArcToActualDisk K c i hi)) := by
  letI := originalWireArcDiskAlgebra c
  let a : Fin 6 := Classical.choose hs
  have ha : a ∈ s := Classical.choose_spec hs
  let b := nativeD5SixChartIndex a
  let q := originalSixSurfaceWhole K b
  letI := nativeD5OriginalSixChartOpen K b
  letI := originalSixArcIncl_open K c b
  refine NativeActualOuterRingSquare.ofExactSpecMapsFiniteIntersection
    (originalSixArcToOld K c) (nativeD5SixToActualCartan K) (nativeD5SixArcToActualDisk K c i hi)
    (originalSixChartOpen K b) (originalSixArcIncl K c b)
    (CommRingCat.ofHom (q.comp (originalBToSurface K)))
    (CommRingCat.ofHom (diskToFirstArcTensor c q))
    (CommRingCat.ofHom (chartToFirstArcTensor c q))
    (originalChart_arc_ring_pushout c q)
    (nativeD5SixToActualCartan_chart K b)
    (nativeD5SixArcToActualDisk_chart K c i hi b)
    (originalSixArcToOld_reads K c b)
    (nativeD5ArcSixOrderedAtlas_inverse K c a).symm
    (nativeD5OriginalSixOrderedAtlas K) s ha rfl
    (fun x => originalSixPairFstDen K b (nativeD5SixChartIndex x))
    (fun x _ => nativeD5OriginalSixPair_preimage K a x) ?_
  intro x _
  have hOpen : originalSixArcToOld K c ⁻¹ᵁ nativeD5OriginalSixOrderedAtlas K x =
      nativeD5ArcSixOrderedAtlas K c x := (nativeD5ArcSixOrderedAtlas_inverse K c x).symm
  exact (congrArg (fun V => originalSixArcIncl K c b ⁻¹ᵁ V) hOpen).trans
    (nativeD5ArcSixPair_preimage K c a x)

#print axioms nativeD5FirstArcSixFiniteOuterRingSquare
end HigherReconstruction.D5ActualAffine
end
