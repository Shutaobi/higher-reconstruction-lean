import D5ActualOriginalRawChosenWireProjection
import D5ActualBundleTransportEndContractionScalar

/-! The actual chosen U sees the genuine original wire hypersurface
scalars, not just the same underlying endomorphism ring. The old
contraction, if specified independently, is identified by its exact
original polynomial read; no replacement of U or e₀ is involved. -/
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

def nativeD5OriginalRawChosenWireEndAlgEquiv
    (π : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)))
    (reads : π ≫ originalWireSurfaceToPolynomial K = i ≫ originalRawAmbientToPolynomial K)
    (U : Z.Modules) :=
  nativeActualTransportEndAlgEquivAlongContraction (nativeD5OriginalRawChosenBundleIso C v hv read)
    U (originalSixWireProjection K) π
    (nativeD5OriginalRawChosenWireProjection_eq_original C v hv read π reads)

theorem nativeD5OriginalRawChosenWireEndEquiv_reads
    (π : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)))
    (reads : π ≫ originalWireSurfaceToPolynomial K = i ≫ originalRawAmbientToPolynomial K)
    (U : Z.Modules) (r : HROriginalWireBase.Surface K) :
    let ε := nativeD5OriginalRawChosenBundleIso C v hv read
    nativeActualTransportEndEquiv ε U
      (nativeActualGlobalEnd_scalarRingHom U (nativeActualContractionGammaHom π r)) =
    nativeActualGlobalEnd_scalarRingHom ((nativeActualBundleTransportAlongIso ε).obj U)
      (nativeActualContractionGammaHom (originalSixWireProjection K) r) :=
  nativeActualTransportEndEquiv_contractionScalar (nativeD5OriginalRawChosenBundleIso C v hv read)
    U (originalSixWireProjection K) π
    (nativeD5OriginalRawChosenWireProjection_eq_original C v hv read π reads) r

#print axioms nativeD5OriginalRawChosenWireEndAlgEquiv
#print axioms nativeD5OriginalRawChosenWireEndEquiv_reads
end HigherReconstruction.D5ActualAffine
end
