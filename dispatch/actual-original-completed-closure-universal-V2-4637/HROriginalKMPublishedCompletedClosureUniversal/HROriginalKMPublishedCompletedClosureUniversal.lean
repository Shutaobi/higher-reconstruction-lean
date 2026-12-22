import HROriginalKMPublishedCompletedClosureCandidate
import HROriginalKMMonoOpenCoverDescent
import HROriginalKMPublishedCompletedGraphMono

/-! On the genuine original completed ambient, the actual original
completed graph is minimal among the closed subschemes containing
its D(dy) graph. All comparison maps are glued on the actual affine
overlap, with no application of a nonflat closure-base-change rule. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedRawFrameCompletedAtlas
open HROriginalKMPrincipalRingScheme HROriginalKMArcSmoothCharts HROriginalKMCompletedNoetherianInput
open HROriginalKMMonoOpenCoverDescent HROriginalKMMonoOverTargetCover HROriginalKMSpecSurjectionMono
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {Z : Scheme.{u}} {j : Z ⟶ completedOriginalAmbient K c i hi}
variable (C : PublishedCompletedClosureCandidate K c i hi j)

include C in
theorem publishedCompletedClosureCandidate_mono : Mono j := by
  refine mono_of_pullback_openCover (completedOriginalAmbientCover K c i hi) j
    (fun a => completedClosureCandidateCut (C.ideal a)) C.chart
    (fun a => completedClosureCandidateCutMap (C.ideal a)) C.cartesian ?_
  intro a
  exact nativeSpec_surjection_mono (CommRingCat.ofHom (Ideal.Quotient.mk (C.ideal a)))
    Ideal.Quotient.mk_surjective

variable (v : (publishedCompletedDySourceOpen K c i hi : Scheme.{u}) ⟶ Z)
variable (hv : v ≫ j = (publishedCompletedDySourceOpen K c i hi).ι ≫ publishedCompletedIntoAmbient K c i hi)
variable (disk : FormalDiskRegular_032C_0AFS.{u}) (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
variable (tag0316 : AdicCompletionNoetherian0316.{u}) (tag07PX : G_Ring_07PX.{u})
variable (tag0AH2 : RegularCompletion_0AH2.{u}) (tag07C1 : RegularBaseChange_07C1.{u})
variable (tag0H7S : RegularAscends_0H7S.{u}) (tag00NP : RegularLocalDomain_00NP.{u})

include C v hv disk poly tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP in
theorem publishedCompletedClosure_actualLocal_factor (a : OriginalPublishedFrameIndex) :
    ∃ h : publishedRawFrameCompleted K c i hi a ⟶ Z,
      h ≫ j = publishedRawFrameCompletedIncl K c i hi a ≫ publishedCompletedIntoAmbient K c i hi := by
  let g := publishedCompletedClosureCandidateDenseRead C v hv a
  have hg := publishedCompletedClosureCandidateDenseRead_ambient C v hv a
  obtain ⟨r, hr, _⟩ := publishedCompletedRawDyFrame_closed_universal K c i hi disk poly
    tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP a (C.ideal a) g hg
  let k : publishedRawFrameCompleted K c i hi a ⟶ completedClosureCandidateCut (C.ideal a) := exactSpecMap r
  have hk : k ≫ completedClosureCandidateCutMap (C.ideal a) =
      publishedRawCompletedChartIntoMarkedAffine K c i hi a := by
    simp only [k, completedClosureCandidateCutMap, publishedRawCompletedChartIntoMarkedAffine,
      exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr.1]
  refine ⟨k ≫ C.chart a, ?_⟩
  rw [Category.assoc, (C.cartesian a).w, ← Category.assoc, hk,
    ← (publishedCompletedChart_over_completed_ambient K c i hi a).w]

include C hv disk poly tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP in
theorem publishedCompletedClosure_universal_on_actual_dy :
    ∃! h : publishedIndependentCompleted K c i hi ⟶ Z,
      h ≫ j = publishedCompletedIntoAmbient K c i hi ∧
      (publishedCompletedDySourceOpen K c i hi).ι ≫ h = v := by
  classical
  choose m hm using publishedCompletedClosure_actualLocal_factor C v hv disk poly
    tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP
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

#print axioms publishedCompletedClosureCandidate_mono
#print axioms publishedCompletedClosure_actualLocal_factor
#print axioms publishedCompletedClosure_universal_on_actual_dy
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
