import HROriginalKMPublishedCompletedSixAtlas
import HROriginalKMRelativeOpenCoverRanges

/-! Every intersection of the actual six affine opens in the independent
completed original scheme is the compact image of the exact affine pair
model. This supplies the affine-intersection condition for
quasi-separatedness over the same affine completed target. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedCompactness
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMRelativeOpenCoverRanges
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedSixPair_isOpen (a b : Option (Fin 5)) :
    IsOpenImmersion (completedSixF K c i hi a b ≫ publishedCompletedSixIncl K c i hi a) := by
  letI := completedSixF_open K c i hi a b
  letI := publishedCompletedSixIncl_open K c i hi a
  infer_instance

theorem publishedCompletedSixPair_range_inter (a b : Option (Fin 5)) :
    Set.range (completedSixF K c i hi a b ≫ publishedCompletedSixIncl K c i hi a).base =
      Set.range (publishedCompletedSixIncl K c i hi a).base ∩ Set.range (publishedCompletedSixIncl K c i hi b).base := by
  let f := publishedCompletedSixIncl K c i hi a
  let g := publishedCompletedSixIncl K c i hi b
  let l := completedSixF K c i hi a b
  letI : IsOpenImmersion g := publishedCompletedSixIncl_open K c i hi b
  have h : Set.range l.base = f.base ⁻¹' Set.range g.base :=
    range_real_left_pullback (publishedCompletedSixPair_pullback K c i hi a b)
  change Set.range (f.base ∘ l.base) = Set.range f.base ∩ Set.range g.base
  rw [Set.range_comp, h, Set.image_preimage_eq_inter_range, Set.inter_comm]

theorem publishedCompletedSixPair_range_compact (a b : Option (Fin 5)) :
    IsCompact (Set.range (publishedCompletedSixIncl K c i hi a).base ∩
      Set.range (publishedCompletedSixIncl K c i hi b).base) := by
  rw [← publishedCompletedSixPair_range_inter K c i hi a b]
  letI : CompactSpace (completedSixPair K c i hi a b) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (secondCompletedArcTensor c (originalSixSurfacePair K a b) i hi)))
  exact isCompact_range (completedSixF K c i hi a b ≫ publishedCompletedSixIncl K c i hi a).base.hom.continuous

#print axioms publishedCompletedSixPair_isOpen
#print axioms publishedCompletedSixPair_range_inter
#print axioms publishedCompletedSixPair_range_compact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedCompactness
