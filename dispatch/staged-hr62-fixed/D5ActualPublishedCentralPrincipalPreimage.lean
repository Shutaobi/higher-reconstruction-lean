import D5ActualPublishedCentralOrderedAtlas
import D5ActualPublishedCompletedCentralOverlap
import D5ActualOriginalCompletedCentralPairPrincipal
import D5ActualSpecOverlapPrincipalPreimage
import D5ActualSpecMapPrincipalRange

/-! Every one of the actual central pair intersections has the
specified principal range, using the image of the original completed
face denominator and exact ordered pair projections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCentralCut HROriginalCompletedCentralCutsFaces
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCentralOrderedPair_preimage (a b : Fin 6) :
    (publishedCompletedCentralCutChartIncl K c i hi (nativeD5SixChartIndex a)) ⁻¹ᵁ
      nativeD5PublishedCentralOrderedAtlas K c i hi b =
      PrimeSpectrum.basicOpen
        (originalCompletedCentralPairFstDen K c i hi (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)) := by
  let a₀ := nativeD5SixChartIndex a
  let b₀ := nativeD5SixChartIndex b
  letI := publishedCompletedCentralCutChart_open K c i hi b₀
  exact nativeActualSpecOverlap_preimage_eq_principal
    (publishedCompletedCentralCutChartIncl K c i hi a₀) (publishedCompletedCentralCutChartIncl K c i hi b₀)
    (publishedCompletedCentralPairLeft K c i hi a₀ b₀) (publishedCompletedCentralPairRight K c i hi a₀ b₀)
    (publishedCompletedCentralCutPair_isPullback K c i hi a₀ b₀)
    (originalCompletedCentralPairFstDen K c i hi a₀ b₀)
    (nativeActualSpecMap_principalRange (CommRingCat.ofHom (originalCompletedCentralPairFst K c i hi a₀ b₀))
      (originalCompletedCentralPairFstDen K c i hi a₀ b₀)
      (originalCompletedCentralPairFstPrincipalEquiv K c i hi a₀ b₀)
      (RingHom.ext (originalCompletedCentralPairFstPrincipalEquiv_reads K c i hi a₀ b₀)))

#print axioms nativeD5PublishedCentralOrderedPair_preimage
end HigherReconstruction.D5ActualAffine
end
