import D5ActualPublishedCompletedPrincipalPreimage
import D5ActualPublishedCentralPrincipalPreimage
import D5ActualOuterRingSquareOnFiniteFaces

/-! Every nonempty ordered original completed face has the actual
structure-ring pushout along t=0. Select one of its same six chart
anchors, then localize by the same exact product of denominators on
both sides. No sheaf or choice of an unrelated central cover is input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas HROriginalPublishedCentralCut
open HROriginalChartCentralCut HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
open HROriginalKMSixCompletedGlueTriple HROriginalKMOriginalArcChartCompletedRings
open HROriginalCompletedCentralCutsFaces Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5PublishedCentralScalarAlgebra : Algebra (Local.BaseRing c) (centralRing K) :=
  (timeMap c).q.toAlgebra

def nativeD5PublishedCentralFaceRingSquare (s : Finset (Fin 6)) (hs : s.Nonempty) :
    letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
    NativeActualOuterRingSquare (publishedCompletedCentralSurface_toGraph K c i hi)
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s)
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi))
      (nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)) := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  let a : Fin 6 := hs.choose
  have ha : a ∈ s := hs.choose_spec
  let a₀ := nativeD5SixChartIndex a
  let QA := originalSixSurfaceWhole K a₀
  let j := publishedCompletedSixIncl K c i hi a₀
  let k := publishedCompletedCentralCutChartIncl K c i hi a₀
  letI := publishedCompletedSixIncl_open K c i hi a₀
  letI := publishedCompletedCentralCutChart_open K c i hi a₀
  let old := CommRingCat.ofHom (completedTargetToSecondArcTensor c QA i hi)
  let new := CommRingCat.ofHom (originalCompletedCentralChartScalar c QA i hi)
  let face := CommRingCat.ofHom (originalCompletedCentralChartProjection c QA i hi)
  let d (b : Fin 6) := originalSixCompletedPairFstDen K c a₀ (nativeD5SixChartIndex b) i hi
  refine NativeActualOuterRingSquare.ofExactSpecMapsFiniteIntersection
    (publishedCompletedCentralSurface_toGraph K c i hi) (publishedIndependentCompletedContraction K c i hi)
    (publishedCompletedCentralSurface_toCentral K c i hi) j k old new face
    (originalCompletedCentralChart_isPushout c QA i hi)
    (publishedCompletedSixIncl_reads_contraction K c i hi a₀)
    (publishedCompletedCentralCutChartIncl_reads_central K c i hi a₀)
    (publishedCompletedCentralCutChart_isPullback K c i hi a₀).w
    (nativeD5PublishedCentralOrderedAtlas_inverse K c i hi a).symm
    (nativeD5PublishedCompletedOrderedAtlas K c i hi) s ha rfl d
    (fun b _ => nativeD5PublishedCompletedOrderedPair_preimage K c i hi a b) ?_
  intro b _
  have sameOpen : (publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ
      nativeD5PublishedCompletedOrderedAtlas K c i hi b = nativeD5PublishedCentralOrderedAtlas K c i hi b :=
    (nativeD5PublishedCentralOrderedAtlas_inverse K c i hi b).symm
  exact (congrArg (fun V => k ⁻¹ᵁ V) sameOpen).trans
    (nativeD5PublishedCentralOrderedPair_preimage K c i hi a b)

#print axioms nativeD5PublishedCentralFaceRingSquare
end HigherReconstruction.D5ActualAffine
end
