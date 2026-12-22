import D5ActualPublishedCentralOrderedAtlas
import D5ActualSpecOverlapPrincipalPreimage
import D5ActualSpecMapPrincipalRange
import HROriginalKMSixCompletedPairPrincipal

/-! The genuine published completed cover (before t=0) is a principal
pair cover, with the same original localizations previously read on
the native atlas and its exact published completed pair pullbacks. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCompletedSixAtlas HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedGlueTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedOrderedPair_preimage (a b : Fin 6) :
    (publishedCompletedSixIncl K c i hi (nativeD5SixChartIndex a)) ⁻¹ᵁ
      nativeD5PublishedCompletedOrderedAtlas K c i hi b =
      PrimeSpectrum.basicOpen
        (originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b) i hi) := by
  let a₀ := nativeD5SixChartIndex a
  let b₀ := nativeD5SixChartIndex b
  letI := publishedCompletedSixIncl_open K c i hi b₀
  exact nativeActualSpecOverlap_preimage_eq_principal
    (publishedCompletedSixIncl K c i hi a₀) (publishedCompletedSixIncl K c i hi b₀)
    (completedSixF K c i hi a₀ b₀) (completedSixT K c i hi a₀ b₀ ≫ completedSixF K c i hi b₀ a₀)
    (publishedCompletedSixPair_pullback K c i hi a₀ b₀)
    (originalSixCompletedPairFstDen K c a₀ b₀ i hi)
    (nativeActualSpecMap_principalRange (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a₀ b₀ i hi))
      (originalSixCompletedPairFstDen K c a₀ b₀ i hi)
      (originalSixCompletedPairFstPrincipalEquiv K c a₀ b₀ i hi)
      (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a₀ b₀ i hi)))

#print axioms nativeD5PublishedCompletedOrderedPair_preimage
end HigherReconstruction.D5ActualAffine
end
