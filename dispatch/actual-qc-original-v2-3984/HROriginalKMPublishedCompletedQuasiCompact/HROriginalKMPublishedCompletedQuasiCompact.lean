import HROriginalKMCompactPreimages
import HROriginalKMPublishedCompletedSixAtlas

/-! The true original completed contraction takes quasi-compact opens
of the exact affine target to quasi-compact inverse images. Compute on its
independently glued six affine charts, with the literal scalar map. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedCompactness
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMCompactPreimages
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local notation "πc" => publishedIndependentCompletedContraction K c i hi

theorem publishedCompletedContraction_principal_preimage_compact (d : Local.BaseRing c) :
    IsCompact ((πc).base ⁻¹' (PrimeSpectrum.basicOpen d).1) := by
  refine isCompact_preimage_of_finite_cover (completedSixChart K c i hi)
    (publishedCompletedSixIncl K c i hi) πc (publishedCompletedSixCover_points K c i hi) _ ?_
  intro a
  rw [publishedCompletedSixIncl_reads_contraction]
  let R := secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi
  let q : Local.BaseRing c →+* R := completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi
  change IsCompact (PrimeSpectrum.comap q ⁻¹' (PrimeSpectrum.basicOpen d).1)
  have h : PrimeSpectrum.comap q ⁻¹' (PrimeSpectrum.basicOpen d).1 =
      (PrimeSpectrum.basicOpen (q d)).1 := rfl
  rw [h]
  exact PrimeSpectrum.isCompact_basicOpen (q d)

theorem publishedCompletedContraction_quasiCompact_preimages
    (U : (Spec (CommRingCat.of (Local.BaseRing c))).Opens) (hC : IsCompact U.1) :
    IsCompact ((πc).base ⁻¹' U.1) :=
  isCompact_preimage_of_spec_principal (πc).base
    (publishedCompletedContraction_principal_preimage_compact K c i hi) U.2 hC

theorem publishedCompleted_isCompact :
    IsCompact (Set.univ : Set (publishedIndependentCompleted K c i hi)) := by
  have hC : IsCompact (Set.univ : Set (PrimeSpectrum (Local.BaseRing c))) := isCompact_univ
  have h := publishedCompletedContraction_quasiCompact_preimages K c i hi ⊤ hC
  simpa only [TopologicalSpace.Opens.coe_top, Set.preimage_univ] using h

#print axioms publishedCompletedContraction_principal_preimage_compact
#print axioms publishedCompletedContraction_quasiCompact_preimages
#print axioms publishedCompleted_isCompact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedCompactness
