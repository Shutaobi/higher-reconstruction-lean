import HROriginalKMOriginalRawClosureCandidate
import HROriginalKMOriginalRawGraphGlobalClosed
import HROriginalKMSpecSurjectionMono
import HROriginalKMMonoOverTargetCover

/-! Every actual affine-quotient candidate of the original graph is a
categorical monomorphism, from its real native cartesian charts.
The constructed published graph itself supplies a candidate without
any extra closure data. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureMono

open W4Universal HROriginalKMSpecSurjectionMono HROriginalKMMonoOverTargetCover
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMOriginalRawGraphAmbientCartesian HROriginalKMRawAllExactPullbacks
open HROriginalKMRawOriginalCoversSix
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance candidateMonoBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance candidateMonoDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

omit [CharZero K] in
theorem originalRawClosureCandidate_mono {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K}
    (C : Candidate K i) : Mono i := by
  refine mono_of_pullback_openCover (literalOriginalAmbientOpenCover K) i
    (fun a => RawCandidateCut K (C.chartIdeal a)) C.chartToCandidate
    (fun a => rawCandidateQuotientInc K (C.chartIdeal a)) C.chart_pullback ?_
  intro a
  exact nativeSpec_surjection_mono (CommRingCat.ofHom (Ideal.Quotient.mk (C.chartIdeal a))) Ideal.Quotient.mk_surjective

def originalRawOwnClosureCandidate : Candidate K (originalRawGraphToGluedAmbient K) where
  chartIdeal a := RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2)
  chartToCandidate a := actualRawFrameIntoSix K a.1 a.2
  chart_pullback a := actualOriginalRawAmbientChart_cartesian K a

theorem originalRawGraphToGluedAmbient_mono : Mono (originalRawGraphToGluedAmbient K) :=
  originalRawClosureCandidate_mono K (originalRawOwnClosureCandidate K)

#print axioms originalRawClosureCandidate_mono
#print axioms originalRawOwnClosureCandidate
#print axioms originalRawGraphToGluedAmbient_mono
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureMono
