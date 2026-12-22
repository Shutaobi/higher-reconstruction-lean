import HROriginalKMIndependentOldRawCandidate
import HROriginalKMOriginalRawClosureCompetitorIso
import HROriginalKMAffineSpecRead

/-! Actual rather than conditional comparison of two presentations.
The second old scheme was glued from the literal original old raw
chart and intersection rings over the original independently glued
ambient. Its 32 pullbacks and dense marked readings are verified.
The native six-chart scheme is compared with that separate object. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas

open W4Universal HROriginalSecondSixthGlue HROriginalKMRawAllExactPullbacks HROriginalKMRawWholeDenseAgreement
open HROriginalKMAffineSpecRead HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawClosureCompetitorIso
open HROriginalKMOriginalRawGraphIntoAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance independentOldIsoAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance independentOldIsoDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance independentOldIsoCut (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

theorem independentOldRawCandidateDense_faithful (a : OriginalPublishedFrameIndex) :
    Function.Injective (originalCandidateChartDenseRead (independentOldRawClosureCandidate K) (independentOldRawDense K)
      (independentOldRawDense_same_ambient K) a) := by
  change Function.Injective (nativeSpecMapRead (originalDenseToCandidateChart (independentOldRawClosureCandidate K)
    (independentOldRawDense K) (independentOldRawDense_same_ambient K) a)).hom
  rw [independentOldRawCandidateDense_on_chart]
  change Function.Injective
    (nativeSpecMapRead (Spec.map (CommRingCat.ofHom ((wholeRawSameSideBaseDense K a.1 a.2).kerLift)))).hom
  rw [nativeSpecMapRead_specMap]
  exact RingHom.kerLift_injective (wholeRawSameSideBaseDense K a.1 a.2)

theorem nativeToIndependentOldRawIso_exists :
    ∃ ε : literalSixChartScheme K ≅ independentOldRawScheme K,
      ε.hom ≫ independentOldRawInAmbient K = originalRawGraphToGluedAmbient K ∧
        originalSixDenseLanding K ≫ ε.hom = independentOldRawDense K :=
  originalRawGraph_iso_of_same_dense_affine_readings (independentOldRawClosureCandidate K) (independentOldRawDense K)
    (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)

def nativeToIndependentOldRawIso : literalSixChartScheme K ≅ independentOldRawScheme K :=
  (nativeToIndependentOldRawIso_exists K).choose

theorem nativeToIndependentOldRawIso_ambient :
    (nativeToIndependentOldRawIso K).hom ≫ independentOldRawInAmbient K = originalRawGraphToGluedAmbient K :=
  (nativeToIndependentOldRawIso_exists K).choose_spec.1

theorem nativeToIndependentOldRawIso_dense :
    originalSixDenseLanding K ≫ (nativeToIndependentOldRawIso K).hom = independentOldRawDense K :=
  (nativeToIndependentOldRawIso_exists K).choose_spec.2

#print axioms independentOldRawCandidateDense_faithful
#print axioms nativeToIndependentOldRawIso_ambient
#print axioms nativeToIndependentOldRawIso_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
