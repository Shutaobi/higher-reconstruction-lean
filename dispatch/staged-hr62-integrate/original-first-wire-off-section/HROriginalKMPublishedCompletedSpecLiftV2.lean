import HROriginalKMClosedChartSpecLift
import HROriginalKMPublishedCompletedGraphMono

/-! Schematic existence and uniqueness of a lift through the exact
independent published completed graph when the ambient test map is
given in one of its actual standard charts. The complete contraction
arrow is recovered, not an independently chosen scalar map. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMClosedChartSpecLift HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedRawFrameCompletedAtlas HROriginalKMMarkedAffineProduct HROriginalRawAmbientFiveFactor
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalCompletedSpecLift_through_actual_ambient_chart
    {V F : CommRingCat.{u}} (ρ : V ⟶ F) (hρ : Function.Injective ρ.hom)
    (a : OriginalPublishedFrameIndex)
    (g : Spec F ⟶ publishedIndependentCompleted K c i hi)
    (v : Spec V ⟶ completedAmbientLocal K c)
    (h : g ≫ publishedCompletedIntoAmbient K c i hi =
      (Spec.map ρ ≫ v) ≫ completedOriginalAmbientIncl K c i hi a) :
    ∃! w : Spec V ⟶ publishedIndependentCompleted K c i hi,
      w ≫ publishedCompletedIntoAmbient K c i hi = v ≫ completedOriginalAmbientIncl K c i hi a ∧
      Spec.map ρ ≫ w = g ∧
      w ≫ publishedIndependentCompletedContraction K c i hi =
        v ≫ markedAffineToBase (Local.BaseRing c) P1Slot := by
  let q := rawOriginalCompletedFiveReadCat K c i hi a
  have hq : Function.Surjective q.hom := rawOriginalCompletedFiveRead_surj K c i hi a
  obtain ⟨w, hw, hu⟩ := existsUnique_specLift_through_closed_chart ρ hρ q hq
    (publishedCompletedIntoAmbient K c i hi) (publishedCompletedIntoAmbient_mono K c i hi)
    (publishedRawFrameCompletedIncl K c i hi a) (completedOriginalAmbientIncl K c i hi a)
    (publishedCompletedChart_over_completed_ambient K c i hi a) g v h
  refine ⟨w, ⟨hw.1, hw.2, ?_⟩, fun z hz => hu z ⟨hz.1, hz.2.1⟩⟩
  calc
    w ≫ publishedIndependentCompletedContraction K c i hi =
        (w ≫ publishedCompletedIntoAmbient K c i hi) ≫ completedOriginalAmbientToBase K c i hi := by
      rw [Category.assoc, publishedCompletedIntoAmbient_reads_target]
    _ = (v ≫ completedOriginalAmbientIncl K c i hi a) ≫ completedOriginalAmbientToBase K c i hi :=
      congrArg (fun z : Spec V ⟶ completedOriginalAmbient K c i hi =>
        z ≫ completedOriginalAmbientToBase K c i hi) hw.1
    _ = v ≫ markedAffineToBase (Local.BaseRing c) P1Slot := by
      rw [Category.assoc, completedOriginalAmbientIncl_reads_base]

#print axioms originalCompletedSpecLift_through_actual_ambient_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
