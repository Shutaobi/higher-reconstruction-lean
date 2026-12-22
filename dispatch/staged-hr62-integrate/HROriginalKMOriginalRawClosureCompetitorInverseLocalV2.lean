import HROriginalKMOriginalRawClosureCandidate
import HROriginalKMOriginalRawGraphAmbientCartesian

/-! When the genuine old raw chart ideals are exactly equal, the
inverse local comparison is the original quotient isomorphism.
We check its entire ambient arrow, not just its points. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso

open W4Universal HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue
open HROriginalKMPrincipalRingScheme
open HROriginalKMRawAllExactPullbacks
universe u
variable {K : Type u} [Field K] [CharZero K]

local instance competitorInverseAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance competitorInverseDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance competitorInverseOriginalCut (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (h : ∀ a : OriginalPublishedFrameIndex,
  C.chartIdeal a = RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

def originalRawCandidateChartInverseAffine (a : OriginalPublishedFrameIndex) :
    RawCandidateCut K (C.chartIdeal a) ⟶ originalRawFrameClosureSpec K a.1 a.2 :=
  exactSpecMap (Ideal.quotEquivOfEq (h a).symm).toRingHom

theorem originalRawCandidateChartInverseAffine_ambient (a : OriginalPublishedFrameIndex) :
    originalRawCandidateChartInverseAffine C h a ≫ originalRawFrameClosureInclusion K a.1 a.2 =
      rawCandidateQuotientInc K (C.chartIdeal a) := by
  let e := Ideal.quotEquivOfEq (h a).symm
  have hm : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))) =
      Ideal.Quotient.mk (C.chartIdeal a) := by
    apply RingHom.ext
    intro x
    change e (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2)) x) = _
    simp only [e, Ideal.quotEquivOfEq_mk]
  change exactSpecMap e.toRingHom ≫
    exactSpecMap (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))) =
      exactSpecMap (Ideal.Quotient.mk (C.chartIdeal a))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hm]

def originalRawCandidateChartInverse (a : OriginalPublishedFrameIndex) :
    RawCandidateCut K (C.chartIdeal a) ⟶ literalSixChartScheme K :=
  originalRawCandidateChartInverseAffine C h a ≫ actualRawFrameIntoSix K a.1 a.2

theorem originalRawCandidateChartInverse_over (a : OriginalPublishedFrameIndex) :
    originalRawCandidateChartInverse C h a ≫ originalRawGraphToGluedAmbient K = C.chartToCandidate a ≫ i := by
  unfold originalRawCandidateChartInverse
  rw [Category.assoc, originalRawGraphToGluedAmbient_reads, originalRawFrameToGluedAmbient,
    ← Category.assoc, originalRawCandidateChartInverseAffine_ambient]
  exact (C.chart_pullback a).w.symm

#print axioms originalRawCandidateChartInverseAffine_ambient
#print axioms originalRawCandidateChartInverse_over
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso
