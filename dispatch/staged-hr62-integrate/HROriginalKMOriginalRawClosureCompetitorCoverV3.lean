import HROriginalKMOriginalRawClosureCompetitorInverseLocal
import HROriginalKMOriginalRawClosureMono

/-! The competing original closed model is covered by its actual
affine quotient pullbacks. Along the exact ideal identification,
the local inverse morphisms glue over the original projective
ambient by monicity of the constructed graph. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawClosureMono
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMRawAllExactPullbacks
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)

omit [CharZero K] in
theorem originalRawCandidate_chart_open (a : OriginalPublishedFrameIndex) :
    IsOpenImmersion (C.chartToCandidate a) := by
  letI := literalOriginalRawAmbientIncl_open K (asOriginalRawProjectiveFrame a)
  rw [← (C.chart_pullback a).isoPullback_hom_fst]
  infer_instance

def originalRawCandidateOpenCover : Scheme.OpenCover.{0} Z :=
  Scheme.Cover.mkOfCovers OriginalPublishedFrameIndex (fun a => RawCandidateCut K (C.chartIdeal a))
    C.chartToCandidate (fun z => by
      obtain ⟨a, p, hp⟩ := (literalOriginalAmbientOpenCover K).exists_eq (i.base z)
      letI := literalOriginalRawAmbientIncl_open K (asOriginalRawProjectiveFrame a)
      have hz : z ∈ Set.range (C.chartToCandidate a).base := by
        rw [nativePullback_range (C.chart_pullback a)]
        exact ⟨p, hp⟩
      obtain ⟨q, hq⟩ := hz
      exact ⟨a, q, hq⟩) (originalRawCandidate_chart_open C)

open W4Universal

local instance competitorCoverAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance competitorCoverDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

variable (h : ∀ a : OriginalPublishedFrameIndex,
  C.chartIdeal a = RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

private theorem originalRawCandidateInverse_compat (a b : OriginalPublishedFrameIndex) :
    pullback.fst ((originalRawCandidateOpenCover C).f a) ((originalRawCandidateOpenCover C).f b) ≫
      originalRawCandidateChartInverse C h a =
    pullback.snd ((originalRawCandidateOpenCover C).f a) ((originalRawCandidateOpenCover C).f b) ≫
      originalRawCandidateChartInverse C h b := by
  letI := originalRawGraphToGluedAmbient_mono K
  apply (cancel_mono (originalRawGraphToGluedAmbient K)).mp
  rw [Category.assoc, Category.assoc, originalRawCandidateChartInverse_over,
    originalRawCandidateChartInverse_over]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun k => k ≫ i) (pullback.condition (f := (originalRawCandidateOpenCover C).f a)
    (g := (originalRawCandidateOpenCover C).f b))

def originalRawCandidateInverse : Z ⟶ literalSixChartScheme K :=
  (originalRawCandidateOpenCover C).glueMorphisms (originalRawCandidateChartInverse C h)
    (originalRawCandidateInverse_compat C h)

theorem originalRawCandidateInverse_reads (a : OriginalPublishedFrameIndex) :
    C.chartToCandidate a ≫ originalRawCandidateInverse C h = originalRawCandidateChartInverse C h a :=
  (originalRawCandidateOpenCover C).ι_glueMorphisms _ (originalRawCandidateInverse_compat C h) a

theorem originalRawCandidateInverse_over :
    originalRawCandidateInverse C h ≫ originalRawGraphToGluedAmbient K = i := by
  apply (originalRawCandidateOpenCover C).hom_ext
  intro a
  change C.chartToCandidate a ≫ (originalRawCandidateInverse C h ≫ originalRawGraphToGluedAmbient K) =
    C.chartToCandidate a ≫ i
  rw [← Category.assoc, originalRawCandidateInverse_reads, originalRawCandidateChartInverse_over]

#print axioms originalRawCandidate_chart_open
#print axioms originalRawCandidateOpenCover
#print axioms originalRawCandidateInverse_over
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso
