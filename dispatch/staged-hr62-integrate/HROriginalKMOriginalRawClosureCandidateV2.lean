import HROriginalKMOriginalRawGraphIntoAmbient
import HROriginalKMAffineSpecRead

/-! A putative closed container for the fixed original dense graph
is described by its actual affine quotient pullbacks. The dense
global factor supplies, by real Scheme pullback and affine read,
the exact ring factor on every original frame. No local factor or
closed graph comparison is assumed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCandidate

open W4Universal HROriginalKMAffineSpecRead HROriginalKMPrincipalRingScheme
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue HROriginalKMRawAllExactPullbacks
open HROriginalKMRawWholeDenseAgreement HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance closureCandidateBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance closureCandidateDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

abbrev NativeOriginalDenseScheme : Scheme.{u} := Spec (CommRingCat.of (OldVDenseU K))

abbrev RawCandidateCut (I : Ideal (FirstOriginalReciprocalRawFour K)) : Scheme.{u} :=
  Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K ⧸ I))

def rawCandidateQuotientInc (I : Ideal (FirstOriginalReciprocalRawFour K)) :
    RawCandidateCut K I ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  exactSpecMap (Ideal.Quotient.mk I)

structure Candidate {Z : Scheme.{u}} (i : Z ⟶ literalOriginalRawAmbient K) where
  chartIdeal : OriginalPublishedFrameIndex → Ideal (FirstOriginalReciprocalRawFour K)
  chartToCandidate : ∀ a, RawCandidateCut K (chartIdeal a) ⟶ Z
  chart_pullback : ∀ a, IsPullback (chartToCandidate a) (rawCandidateQuotientInc K (chartIdeal a)) i
    (literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a))

variable {K}
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K}
variable (C : Candidate K i) (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)

def originalDenseToRawAmbientChart (a : OriginalPublishedFrameIndex) :
    NativeOriginalDenseScheme K ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  originalRawFrameDenseToClosure K a.1 a.2 ≫ originalRawFrameClosureInclusion K a.1 a.2

theorem originalDenseToRawAmbientChart_read (a : OriginalPublishedFrameIndex) :
    originalDenseToRawAmbientChart a ≫ literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) =
      originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K := by
  have h := congrArg (fun x => x ≫ originalRawGraphToGluedAmbient K) (actualRawFrameIntoSix_reads_dense K a.1 a.2)
  simpa only [originalDenseToRawAmbientChart, Category.assoc, originalRawGraphToGluedAmbient_reads,
    originalRawFrameToGluedAmbient] using h

def originalDenseToCandidateChart (a : OriginalPublishedFrameIndex) :
    NativeOriginalDenseScheme K ⟶ RawCandidateCut K (C.chartIdeal a) :=
  (C.chart_pullback a).lift v (originalDenseToRawAmbientChart a)
    (hv.trans (originalDenseToRawAmbientChart_read a).symm)

theorem originalDenseToCandidateChart_global (a : OriginalPublishedFrameIndex) :
    originalDenseToCandidateChart C v hv a ≫ C.chartToCandidate a = v :=
  (C.chart_pullback a).lift_fst _ _ _

theorem originalDenseToCandidateChart_raw (a : OriginalPublishedFrameIndex) :
    originalDenseToCandidateChart C v hv a ≫ rawCandidateQuotientInc K (C.chartIdeal a) =
      originalDenseToRawAmbientChart a :=
  (C.chart_pullback a).lift_snd _ _ _

def originalCandidateChartDenseRead (a : OriginalPublishedFrameIndex) :
    FirstOriginalReciprocalRawFour K ⧸ C.chartIdeal a →+* OldVDenseU K :=
  (nativeSpecMapRead (originalDenseToCandidateChart C v hv a)).hom

theorem originalCandidateChartDenseRead_factor (a : OriginalPublishedFrameIndex) :
    (originalCandidateChartDenseRead C v hv a).comp (Ideal.Quotient.mk (C.chartIdeal a)) =
      wholeRawSameSideBaseDense K a.1 a.2 := by
  have h := congrArg (fun z : NativeOriginalDenseScheme K ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) =>
      nativeSpecMapRead z) (originalDenseToCandidateChart_raw C v hv a)
  change nativeSpecMapRead (originalDenseToCandidateChart C v hv a ≫ rawCandidateQuotientInc K (C.chartIdeal a)) =
    nativeSpecMapRead (originalDenseToRawAmbientChart a) at h
  rw [nativeSpecMapRead_comp, rawCandidateQuotientInc, exactSpecMap, nativeSpecMapRead_specMap,
    originalDenseToRawAmbientChart, originalRawFrameDenseToClosure_ambient, nativeSpecMapRead_specMap] at h
  exact congrArg (fun z => z.hom) h

theorem originalCandidateChartDenseRead_reads (a : OriginalPublishedFrameIndex) :
    Spec.map (CommRingCat.ofHom (originalCandidateChartDenseRead C v hv a)) =
      originalDenseToCandidateChart C v hv a :=
  nativeSpecMap_from_read (originalDenseToCandidateChart C v hv a)

#print axioms originalDenseToRawAmbientChart_read
#print axioms originalDenseToCandidateChart_global
#print axioms originalDenseToCandidateChart_raw
#print axioms originalCandidateChartDenseRead_factor
#print axioms originalCandidateChartDenseRead_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCandidate
