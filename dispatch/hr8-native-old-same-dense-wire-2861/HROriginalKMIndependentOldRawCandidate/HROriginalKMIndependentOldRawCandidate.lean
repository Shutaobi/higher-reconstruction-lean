import HROriginalKMIndependentOldRawCartesian
import HROriginalKMIndependentOldRawDense
import HROriginalKMOriginalRawClosureCandidate

/-! Instantiate the actual competing closure with the independently
constructed old Scheme and its native old 32 affine quotient
pullbacks. Its dense marking reads the same original ambient map. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open W4Universal HROriginalKMRawAllExactPullbacks HROriginalKMRawAllNativeGlue HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawGraphIntoAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance independentOldCandidateBefore : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance independentOldCandidateDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

def independentOldRawClosureCandidate : Candidate K (independentOldRawInAmbient K) where
  chartIdeal a := RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2)
  chartToCandidate a := independentOldRawChartIncl K a
  chart_pullback a := independentOldRawChart_cartesian K a

theorem independentOldRawDense_same_ambient :
    independentOldRawDense K ≫ independentOldRawInAmbient K =
      originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K := by
  unfold independentOldRawDense
  rw [Category.assoc, independentOldRawChartIncl_over]
  rw [← actualRawFrameIntoSix_reads_dense K independentOldRawBaseFrame.1 independentOldRawBaseFrame.2,
    Category.assoc, originalRawGraphToGluedAmbient_reads]
  rfl

theorem independentOldRawCandidateDense_on_chart (a : OriginalPublishedFrameIndex) :
    originalDenseToCandidateChart (independentOldRawClosureCandidate K) (independentOldRawDense K)
      (independentOldRawDense_same_ambient K) a = originalRawFrameDenseToClosure K a.1 a.2 := by
  let C := independentOldRawClosureCandidate K
  have hp := C.chart_pullback a
  apply hp.hom_ext
  · rw [originalDenseToCandidateChart_global]
    exact (independentOldRawDense_reads K a).symm
  · rw [originalDenseToCandidateChart_raw]
    rfl

#print axioms independentOldRawClosureCandidate
#print axioms independentOldRawDense_same_ambient
#print axioms independentOldRawCandidateDense_on_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
