import D5ActualOriginalRawChosenBundleOverLiftedTarget
import D5ActualBundleTransportEndContractionScalar

/-! Keep the exact same chosen original module and scalar action
through the graph extension uniquely determined by the old chart
data. Scalar compatibility uses the stated actual lifts, not an
unrelated ring change across the graph. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawAllExactPullbacks
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ j : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv j))

theorem nativeD5OriginalRawChosenBundleEnd_contractionScalar {R S : CommRingCat.{u}}
    (γ : literalOriginalRawAmbient K ⟶ Spec R) (a : R ⟶ S) [Mono (Spec.map a)]
    (π : literalSixChartScheme K ⟶ Spec S) (π' : Z ⟶ Spec S)
    (hπ : π ≫ Spec.map a = originalRawGraphToGluedAmbient K ≫ γ)
    (hπ' : π' ≫ Spec.map a = i ≫ γ) (U : Z.Modules) (r : S) :
    let ε := nativeD5OriginalRawChosenBundleIso C v hv read
    nativeActualTransportEndEquiv ε U
      (nativeActualGlobalEnd_scalarRingHom U (nativeActualContractionGammaHom π' r)) =
    nativeActualGlobalEnd_scalarRingHom ((nativeActualBundleTransportAlongIso ε).obj U)
      (nativeActualContractionGammaHom π r) :=
  nativeActualTransportEndEquiv_contractionScalar
    (nativeD5OriginalRawChosenBundleIso C v hv read) U π π'
    (nativeD5OriginalRawChosenBundleIso_over_liftedTarget C v hv read γ a π π' hπ hπ') r

def nativeD5OriginalRawChosenBundleEndAlgEquivOverLiftedTarget {R S : CommRingCat.{u}}
    (γ : literalOriginalRawAmbient K ⟶ Spec R) (a : R ⟶ S) [Mono (Spec.map a)]
    (π : literalSixChartScheme K ⟶ Spec S) (π' : Z ⟶ Spec S)
    (hπ : π ≫ Spec.map a = originalRawGraphToGluedAmbient K ≫ γ)
    (hπ' : π' ≫ Spec.map a = i ≫ γ) (U : Z.Modules) :=
  nativeActualTransportEndAlgEquivAlongContraction
    (nativeD5OriginalRawChosenBundleIso C v hv read) U π π'
    (nativeD5OriginalRawChosenBundleIso_over_liftedTarget C v hv read γ a π π' hπ hπ')

#print axioms nativeD5OriginalRawChosenBundleEnd_contractionScalar
#print axioms nativeD5OriginalRawChosenBundleEndAlgEquivOverLiftedTarget
end HigherReconstruction.D5ActualAffine
end
