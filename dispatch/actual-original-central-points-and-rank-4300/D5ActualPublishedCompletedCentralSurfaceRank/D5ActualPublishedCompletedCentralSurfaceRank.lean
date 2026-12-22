import D5ActualCentralCutPrimePoints
import D5ActualPublishedCompletedCentralCutRank
import D5ActualPublishedCompletedCentralSurface

/-! A genuine nonzero original vertex summand retains a nonzero
rank at an actual point of the *scheme* cut by t=0. This transports
a point via the literal quotient of an actual named chart; it is not
an identification with the reduced exceptional fibre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas HROriginalPublishedCentralCut
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalChartCentralCut
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualPublishedCentralSurface_rank_survives
    (proper_on_points : IsClosedMap (publishedIndependentCompletedContraction K c i hi).base)
    (rank : publishedIndependentCompleted K c i hi → ℕ)
    (zeroRank_open : IsOpen {x | rank x = 0})
    (positive_somewhere : ∃ x, rank x ≠ 0) :
    ∃ y : publishedCompletedCentralSurface K c i hi,
      rank ((publishedCompletedCentralSurface_toGraph K c i hi).base y) ≠ 0 := by
  obtain ⟨x, ht, hx⟩ := actualPublishedCompletedCentralCut_rank_survives K c i hi
    proper_on_points rank zeroRank_open positive_somewhere
  obtain ⟨a, y, hy⟩ := publishedCompletedSixCover_points K c i hi x
  rw [← hy] at ht
  change Local.time c ∈ (((publishedCompletedSixIncl K c i hi a) ≫
    publishedIndependentCompletedContraction K c i hi).base y : PrimeSpectrum (Local.BaseRing c)).asIdeal at ht
  rw [publishedCompletedSixIncl_reads_contraction] at ht
  let q := originalSixSurfaceWhole K a
  let tₐ := completedTargetToSecondArcTensor c q i hi (Local.time c)
  let yₐ : PrimeSpectrum (secondCompletedArcTensor c q i hi) := y
  change tₐ ∈ yₐ.asIdeal at ht
  obtain ⟨z, hz⟩ := (actualCentralCutPrimePoints_iff tₐ yₐ).mpr ht
  let zₐ : publishedCompletedCentralCutChart K c i hi a := z
  change (publishedCompletedCentralCutChart_toCompleted K c i hi a).base zₐ = y at hz
  let incl := publishedCompletedCentralCutChartIncl K c i hi a
  let π := publishedCompletedCentralSurface_toGraph K c i hi
  let j := publishedCompletedSixIncl K c i hi a
  let p := publishedCompletedCentralCutChart_toCompleted K c i hi a
  have h : incl ≫ π = p ≫ j := (publishedCompletedCentralCutChart_isPullback K c i hi a).w
  have hpoint : π.base (incl.base zₐ) = x := by
    change (incl ≫ π).base zₐ = x
    rw [h, Scheme.comp_base_apply, hz, hy]
  exact ⟨incl.base zₐ, hpoint.symm ▸ hx⟩

#print axioms actualPublishedCentralSurface_rank_survives
end HigherReconstruction.D5ActualAffine
end
