import HROriginalKMPublishedRawCompletedDenseClosureFrames

/-! The actual 32 principal pieces D(dy) map to the true inverse-image
open of the same completed contraction. These are not pieces in an
auxiliary or rescaled ambient. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalPublishedIndependentCompleted HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def originalCompletedDyTargetOpen (c : K) : (Spec (CommRingCat.of (Local.BaseRing c))).Opens :=
  PrimeSpectrum.basicOpen (Local.dy c)

def publishedCompletedDySourceOpen : (publishedIndependentCompleted K c i hi).Opens :=
  (publishedIndependentCompletedContraction K c i hi) ⁻¹ᵁ originalCompletedDyTargetOpen K c

theorem publishedCompletedRawDyFrameIntoChart_range (a : OriginalPublishedFrameIndex) :
    Set.range (publishedCompletedRawDyFrameIntoChart K c i hi a).base =
      (PrimeSpectrum.basicOpen (publishedRawCompletedDyDen K c i hi a) :
        Set (PrimeSpectrum (originalCompletedFiveChartRing K c i hi a))) :=
  exactPrincipalSpec_range (publishedRawCompletedDyDen K c i hi a)

theorem publishedCompletedRawDyComposite_range (a : OriginalPublishedFrameIndex) :
    Set.range (publishedCompletedRawDyFrameIntoChart K c i hi a ≫
      publishedRawFrameCompletedIncl K c i hi a).base ⊆
      Set.range (publishedCompletedDySourceOpen K c i hi).ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  rw [Scheme.comp_base_apply]
  have hx : (publishedCompletedRawDyFrameIntoChart K c i hi a).base x ∈
      Set.range (publishedCompletedRawDyFrameIntoChart K c i hi a).base := ⟨x, rfl⟩
  rw [publishedCompletedRawDyFrameIntoChart_range] at hx
  change (publishedCompletedRawDyFrameIntoChart K c i hi a).base x ∈
    (publishedRawFrameCompletedIncl K c i hi a).base ⁻¹'
      ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
        (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c))))
  rw [publishedCompletedRawDy_on_actual_chart]
  exact hx

def publishedCompletedRawDyFrameToOpen (a : OriginalPublishedFrameIndex) :
    publishedCompletedRawDyFrame K c i hi a ⟶ (publishedCompletedDySourceOpen K c i hi) :=
  IsOpenImmersion.lift (publishedCompletedDySourceOpen K c i hi).ι
    (publishedCompletedRawDyFrameIntoChart K c i hi a ≫ publishedRawFrameCompletedIncl K c i hi a)
    (publishedCompletedRawDyComposite_range K c i hi a)

theorem publishedCompletedRawDyFrameToOpen_inclusion (a : OriginalPublishedFrameIndex) :
    publishedCompletedRawDyFrameToOpen K c i hi a ≫ (publishedCompletedDySourceOpen K c i hi).ι =
      publishedCompletedRawDyFrameIntoChart K c i hi a ≫ publishedRawFrameCompletedIncl K c i hi a :=
  IsOpenImmersion.lift_fac _ _ _

#print axioms publishedCompletedRawDyFrameIntoChart_range
#print axioms publishedCompletedRawDyComposite_range
#print axioms publishedCompletedRawDyFrameToOpen_inclusion
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
