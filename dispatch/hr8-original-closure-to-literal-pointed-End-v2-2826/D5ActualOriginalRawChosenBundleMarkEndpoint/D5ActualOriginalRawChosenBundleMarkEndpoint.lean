import D5ActualOriginalRawChosenBundleIso
import D5ActualOriginalSixChosenBundleMarkEndpointV2

/-! Bind the independently specified original raw graph to the
actual transport of the same chosen bundle. The graph comparison
is computed from the actual dense chart reads; no other epsilon
is supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K] (c i₀ : K) (hi : i₀ ^ 2 = -1)
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ a : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv a))

def nativeD5OriginalRawChosenBundleCompletedMark :=
  nativeD5OriginalSixCompletedPointed_reads_chosen_original_mark K c i₀ hi
    (nativeD5OriginalRawChosenBundleIso C v hv read)

#print axioms nativeD5OriginalRawChosenBundleCompletedMark
end HigherReconstruction.D5ActualAffine
end
