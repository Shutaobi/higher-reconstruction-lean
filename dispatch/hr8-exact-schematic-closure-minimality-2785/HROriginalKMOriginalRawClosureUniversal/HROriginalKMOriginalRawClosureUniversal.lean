import HROriginalKMOriginalRawClosureCandidate
import HROriginalKMOriginalGraphGluingUniversal

/-! The actual globally glued original graph is the scheme-theoretic
closure of the fixed marked dense graph in the independently glued
raw projective ambient. This universal factorization glues the
already certified affine quotient factorization; uniqueness is over
the actual ambient. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureUniversal

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue HROriginalKMRawAllExactPullbacks
open HROriginalKMRawWholeDenseAgreement HROriginalKMOriginalGraphGluingUniversal
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawClosureCandidate
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K}
variable (C : Candidate K i) (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)

def originalRawClosureLocalCompare (a : OriginalPublishedFrameIndex) : originalRawFrameClosureSpec K a.1 a.2 ⟶ Z :=
  originalRawFrameClosure_compare K a.1 a.2 (C.chartIdeal a) (originalCandidateChartDenseRead C v hv a)
    (originalCandidateChartDenseRead_factor C v hv a) ≫ C.chartToCandidate a

theorem originalRawClosureLocalCompare_ambient (a : OriginalPublishedFrameIndex) :
    originalRawClosureLocalCompare C v hv a ≫ i = originalRawFrameToGluedAmbient K a := by
  unfold originalRawClosureLocalCompare
  rw [Category.assoc, (C.chart_pullback a).w, ← Category.assoc]
  exact congrArg (fun k => k ≫ literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a))
    (originalRawFrameClosure_compare_ambient K a.1 a.2 _ _ (originalCandidateChartDenseRead_factor C v hv a))

theorem originalRawClosureLocalCompare_dense (a : OriginalPublishedFrameIndex) :
    originalRawFrameDenseToClosure K a.1 a.2 ≫ originalRawClosureLocalCompare C v hv a = v := by
  unfold originalRawClosureLocalCompare
  rw [← Category.assoc, originalRawFrameClosure_compare_dense, originalCandidateChartDenseRead_reads]
  exact originalDenseToCandidateChart_global C v hv a

variable [Mono i]

theorem originalRawClosureLocalCompare_compatible (a b : OriginalPublishedFrameIndex) :
    originalPublishedRawPair_left K a.1 b.1 a.2 b.2 ≫ originalRawClosureLocalCompare C v hv a =
      originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ originalRawClosureLocalCompare C v hv b := by
  apply (cancel_mono i).mp
  simpa only [Category.assoc, originalRawClosureLocalCompare_ambient] using
    originalRawFrameToGluedAmbient_compatible K a b

def originalRawClosureCompare : literalSixChartScheme K ⟶ Z :=
  originalGraphGlueHom K (originalRawClosureLocalCompare C v hv) (originalRawClosureLocalCompare_compatible C v hv)

theorem originalRawClosureCompare_reads (a : OriginalPublishedFrameIndex) :
    actualRawFrameIntoSix K a.1 a.2 ≫ originalRawClosureCompare C v hv = originalRawClosureLocalCompare C v hv a :=
  originalGraphGlueHom_reads K (originalRawClosureLocalCompare C v hv)
    (originalRawClosureLocalCompare_compatible C v hv) a

theorem originalRawClosureCompare_ambient : originalRawClosureCompare C v hv ≫ i = originalRawGraphToGluedAmbient K := by
  apply (actualRawFramesCoverSix K).hom_ext
  intro a
  change actualRawFrameIntoSix K a.1 a.2 ≫ (originalRawClosureCompare C v hv ≫ i) =
    actualRawFrameIntoSix K a.1 a.2 ≫ originalRawGraphToGluedAmbient K
  rw [← Category.assoc, originalRawClosureCompare_reads, originalRawClosureLocalCompare_ambient,
    originalRawGraphToGluedAmbient_reads]

theorem originalRawClosureCompare_dense : originalSixDenseLanding K ≫ originalRawClosureCompare C v hv = v := by
  let a : OriginalPublishedFrameIndex := (false, fun _ => false)
  rw [← actualRawFrameIntoSix_reads_dense K a.1 a.2, Category.assoc, originalRawClosureCompare_reads]
  exact originalRawClosureLocalCompare_dense C v hv a

include C hv in
theorem originalRawClosureUniversal :
    ∃! h : literalSixChartScheme K ⟶ Z, h ≫ i = originalRawGraphToGluedAmbient K ∧ originalSixDenseLanding K ≫ h = v := by
  refine ⟨originalRawClosureCompare C v hv,
    ⟨originalRawClosureCompare_ambient C v hv, originalRawClosureCompare_dense C v hv⟩, ?_⟩
  intro h hh
  exact (cancel_mono i).mp (hh.1.trans (originalRawClosureCompare_ambient C v hv).symm)

#print axioms originalRawClosureLocalCompare_ambient
#print axioms originalRawClosureLocalCompare_dense
#print axioms originalRawClosureCompare_ambient
#print axioms originalRawClosureCompare_dense
#print axioms originalRawClosureUniversal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureUniversal
