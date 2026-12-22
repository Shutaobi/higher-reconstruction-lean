import D5ActualOriginalWireSurfacePolynomialMono
import D5ActualOriginalRawChosenBundleIso

/-! The actual raw original graph's genuine contraction to the
original wire hypersurface is forced by its polynomial coordinates.
The lift through the actual equation quotient is canonical, and
agrees with any originally specified contraction satisfying that
specific same-coordinate equation. The input C and its dense reads
are the exact independent original graph data. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMNamedSixFaithfulTarget
universe u
variable {K : Type u} [Field K] [CharZero K]
local instance rawChosenWireSurfaceRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ j : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv j))

def nativeD5OriginalRawChosenWireProjection : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  (nativeD5OriginalRawChosenBundleIso C v hv read).inv ≫ originalSixWireProjection K

theorem nativeD5OriginalRawChosenWireProjection_reads_polynomial :
    nativeD5OriginalRawChosenWireProjection C v hv read ≫ originalWireSurfaceToPolynomial K =
      i ≫ originalRawAmbientToPolynomial K := by
  change ((nativeD5OriginalRawChosenBundleIso C v hv read).inv ≫ originalSixWireProjection K) ≫
    originalWireSurfaceToPolynomial K = _
  rw [Category.assoc, ← originalRawGraph_over_polynomial K]
  exact nativeD5OriginalRawChosenBundleIso_over_target C v hv read (originalRawAmbientToPolynomial K)

theorem nativeD5OriginalRawChosenWireProjection_eq_original
    (π : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)))
    (reads : π ≫ originalWireSurfaceToPolynomial K = i ≫ originalRawAmbientToPolynomial K) :
    nativeD5OriginalRawChosenWireProjection C v hv read = π := by
  letI := nativeD5OriginalWireSurfaceToPolynomial_mono K
  exact (cancel_mono (originalWireSurfaceToPolynomial K)).mp
    ((nativeD5OriginalRawChosenWireProjection_reads_polynomial C v hv read).trans reads.symm)

include C v hv read in
theorem nativeD5OriginalRawChosenWireProjection_existsUnique :
    ∃! π : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)),
      π ≫ originalWireSurfaceToPolynomial K = i ≫ originalRawAmbientToPolynomial K :=
  ⟨nativeD5OriginalRawChosenWireProjection C v hv read,
    nativeD5OriginalRawChosenWireProjection_reads_polynomial C v hv read,
    fun π h => (nativeD5OriginalRawChosenWireProjection_eq_original C v hv read π h).symm⟩

#print axioms nativeD5OriginalRawChosenWireProjection_reads_polynomial
#print axioms nativeD5OriginalRawChosenWireProjection_eq_original
#print axioms nativeD5OriginalRawChosenWireProjection_existsUnique
end HigherReconstruction.D5ActualAffine
end
