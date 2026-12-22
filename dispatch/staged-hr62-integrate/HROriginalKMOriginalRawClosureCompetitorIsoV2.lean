import HROriginalKMOriginalRawClosureCompetitorIdeals
import HROriginalKMOriginalRawClosureCompetitorCover
import HROriginalKMOriginalRawClosureEveryClosed

/-! A separately realized closed original graph with the same actual
dense affine evaluations is isomorphic to the constructed graph over
both the original ambient and the marked dense graph. The inverse
uses the original raw quotients and their exact cover. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawClosureMono
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue
open HROriginalKMRawAllExactPullbacks
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem originalRawGraph_iso_of_same_dense_affine_readings
    {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
    (v : NativeOriginalDenseScheme K ⟶ Z)
    (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
    (hinj : ∀ a : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv a)) :
    ∃ e : literalSixChartScheme K ≅ Z,
      e.hom ≫ i = originalRawGraphToGluedAmbient K ∧ originalSixDenseLanding K ≫ e.hom = v := by
  have h := fun a => originalRawCandidateIdeal_of_dense_injective C v hv a (hinj a)
  obtain ⟨w, hw, _⟩ := originalRawClosureUniversal_for_actual_closed_subschemes C v hv
  let b := originalRawCandidateInverse C h
  have hb : b ≫ originalRawGraphToGluedAmbient K = i := originalRawCandidateInverse_over C h
  letI := originalRawGraphToGluedAmbient_mono K
  letI := originalRawClosureCandidate_mono K C
  have hwb : w ≫ b = 𝟙 _ := by
    apply (cancel_mono (originalRawGraphToGluedAmbient K)).mp
    rw [Category.assoc, hb, hw.1, Category.id_comp]
  have hbw : b ≫ w = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hw.1, hb, Category.id_comp]
  exact ⟨⟨w, b, hwb, hbw⟩, hw⟩

#print axioms originalRawGraph_iso_of_same_dense_affine_readings
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso
