import HROriginalKMPublishedRawCompletedDyRegularDensity
import HROriginalKMPublishedCompletedClosureUniversal

/-! The actual completed schematic closure property with no named
regular-local, G-ring, or reducedness input. The new ingredient is the
checked regular germ on each of the actual completed source charts. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedAtlas
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMPrincipalRingScheme
open HROriginalKMMonoOpenCoverDescent
universe u

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedRawDyFrame_closed_universal_withoutRegularityInputs
    (a : OriginalPublishedFrameIndex) (I : Ideal (PublishedCompletedPolynomialFrameRing (Local.BaseRing c)))
    (g : PublishedCompletedPolynomialFrameRing (Local.BaseRing c) ⧸ I →+* PublishedCompletedDenseFrameRing K c i hi a)
    (hg : g.comp (Ideal.Quotient.mk I) = publishedCompletedRawDyDenseRead K c i hi a) :
    ∃! h : PublishedCompletedPolynomialFrameRing (Local.BaseRing c) ⧸ I →+* originalCompletedFiveChartRing K c i hi a,
      h.comp (Ideal.Quotient.mk I) = rawOriginalCompletedFiveRead K c i hi a ∧
      (algebraMap (originalCompletedFiveChartRing K c i hi a)
        (PublishedCompletedDenseFrameRing K c i hi a)).comp h = g :=
  ActualGraphCut.closedFactor_to_givenChart_unique (rawOriginalCompletedFiveRead K c i hi a)
    (algebraMap (originalCompletedFiveChartRing K c i hi a) (PublishedCompletedDenseFrameRing K c i hi a))
    (publishedCompletedRawDyDenseRead_kernel_withoutRegularityInputs K c i hi a) I g hg

variable {K c i hi} {Z : Scheme.{u}} {j : Z ⟶ completedOriginalAmbient K c i hi}
variable (C : PublishedCompletedClosureCandidate K c i hi j)
variable (v : (publishedCompletedDySourceOpen K c i hi : Scheme.{u}) ⟶ Z)
variable (hv : v ≫ j = (publishedCompletedDySourceOpen K c i hi).ι ≫ publishedCompletedIntoAmbient K c i hi)

include C v hv in
theorem publishedCompletedClosure_actualLocal_factor_withoutRegularityInputs (a : OriginalPublishedFrameIndex) :
    ∃ h : publishedRawFrameCompleted K c i hi a ⟶ Z,
      h ≫ j = publishedRawFrameCompletedIncl K c i hi a ≫ publishedCompletedIntoAmbient K c i hi := by
  let g := publishedCompletedClosureCandidateDenseRead C v hv a
  have hg := publishedCompletedClosureCandidateDenseRead_ambient C v hv a
  obtain ⟨r, hr, _⟩ := publishedCompletedRawDyFrame_closed_universal_withoutRegularityInputs K c i hi a (C.ideal a) g hg
  let k : publishedRawFrameCompleted K c i hi a ⟶ completedClosureCandidateCut (C.ideal a) := exactSpecMap r
  have hk : k ≫ completedClosureCandidateCutMap (C.ideal a) =
      publishedRawCompletedChartIntoMarkedAffine K c i hi a := by
    simp only [k, completedClosureCandidateCutMap, publishedRawCompletedChartIntoMarkedAffine,
      exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr.1]
  refine ⟨k ≫ C.chart a, ?_⟩
  rw [Category.assoc, (C.cartesian a).w, ← Category.assoc, hk,
    ← (publishedCompletedChart_over_completed_ambient K c i hi a).w]

include C hv in
theorem publishedCompletedClosure_universal_withoutRegularityInputs :
    ∃! h : publishedIndependentCompleted K c i hi ⟶ Z,
      h ≫ j = publishedCompletedIntoAmbient K c i hi ∧
      (publishedCompletedDySourceOpen K c i hi).ι ≫ h = v := by
  classical
  choose m hm using publishedCompletedClosure_actualLocal_factor_withoutRegularityInputs C v hv
  let A := publishedRawFrameCompletedCover K c i hi
  letI : Mono j := publishedCompletedClosureCandidate_mono C
  let h := monoOpenCoverDescend A (publishedCompletedIntoAmbient K c i hi) j m hm
  have hh : h ≫ j = publishedCompletedIntoAmbient K c i hi :=
    monoOpenCoverDescend_over A (publishedCompletedIntoAmbient K c i hi) j m hm
  refine ⟨h, ⟨hh, ?_⟩, ?_⟩
  · apply (cancel_mono j).mp
    rw [Category.assoc, hh, hv]
  · intro k hk
    exact (cancel_mono j).mp (hk.1.trans hh.symm)

#print axioms publishedCompletedRawDyFrame_closed_universal_withoutRegularityInputs
#print axioms publishedCompletedClosure_actualLocal_factor_withoutRegularityInputs
#print axioms publishedCompletedClosure_universal_withoutRegularityInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
