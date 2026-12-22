import D5ActualSpecOverlapPrincipalPreimage
import D5ActualSpecMapPrincipalRange
import D5ActualOriginalCompletedOrderedAtlas
import HROriginalKMSixCompletedPairPrincipal

/-! Principal pair readbacks on the literal two actual inverse
covers, not on auxiliary Spec charts identified only pointwise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)

theorem nativeD5ArcSixPair_preimage (a b : Fin 6) :
    originalSixArcIncl K c (nativeD5SixChartIndex a) ⁻¹ᵁ nativeD5ArcSixOrderedAtlas K c b =
      PrimeSpectrum.basicOpen
        (originalSixArcPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)) := by
  let i := nativeD5SixChartIndex a
  let j := nativeD5SixChartIndex b
  letI := originalSixArcIncl_open K c j
  exact nativeActualSpecOverlap_preimage_eq_principal
    (originalSixArcIncl K c i) (originalSixArcIncl K c j)
    (arcSixF K c i j) (arcSixT K c i j ≫ arcSixF K c j i)
    (originalSixArcPairPullbackInGlued K c i j) (originalSixArcPairFstDen K c i j)
    (nativeActualSpecMap_principalRange (CommRingCat.ofHom (originalSixArcPairFstMap K c i j))
      (originalSixArcPairFstDen K c i j) (originalSixArcPairFstPrincipalEquiv K c i j)
      (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K c i j)))

variable (i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedSixPair_preimage (a b : Fin 6) :
    originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a) ⁻¹ᵁ nativeD5CompletedSixOrderedAtlas K c i hi b =
      PrimeSpectrum.basicOpen
        (originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b) i hi) := by
  let a₀ := nativeD5SixChartIndex a
  let b₀ := nativeD5SixChartIndex b
  letI := originalSixCompletedIncl_open K c i hi b₀
  exact nativeActualSpecOverlap_preimage_eq_principal
    (originalSixCompletedIncl K c i hi a₀) (originalSixCompletedIncl K c i hi b₀)
    (completedSixF K c i hi a₀ b₀)
    (completedSixT K c i hi a₀ b₀ ≫ completedSixF K c i hi b₀ a₀)
    (originalSixCompletedPairPullbackInGlued K c i hi a₀ b₀)
    (originalSixCompletedPairFstDen K c a₀ b₀ i hi)
    (nativeActualSpecMap_principalRange (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a₀ b₀ i hi))
      (originalSixCompletedPairFstDen K c a₀ b₀ i hi)
      (originalSixCompletedPairFstPrincipalEquiv K c a₀ b₀ i hi)
      (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a₀ b₀ i hi)))

#print axioms nativeD5ArcSixPair_preimage
#print axioms nativeD5CompletedSixPair_preimage
end HigherReconstruction.D5ActualAffine
end
