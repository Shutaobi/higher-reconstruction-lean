import HROriginalKMOriginalRawClosureUniversal
import HROriginalKMOriginalRawClosureMono

/-! The original graph closure's universal property for all competing
actual affine-quotient closed subschemes: their monomorphism
is a conclusion of the existing chart data, not an extra input. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureMono

open HROriginalSecondSixthGlue HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureUniversal HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem originalRawClosureUniversal_for_actual_closed_subschemes
    {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
    (v : NativeOriginalDenseScheme K ⟶ Z)
    (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K) :
    ∃! h : literalSixChartScheme K ⟶ Z,
      h ≫ i = originalRawGraphToGluedAmbient K ∧ originalSixDenseLanding K ≫ h = v := by
  letI := originalRawClosureCandidate_mono K C
  exact originalRawClosureUniversal C v hv

#print axioms originalRawClosureUniversal_for_actual_closed_subschemes
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureMono
