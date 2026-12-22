import D5ActualOriginalRawChosenWireEndAlgebra
import D5ActualOriginalArcEndManuscriptCenter
import D5ActualOriginalSixGlobalBaseScalarReads

/-! Restrict the same genuine wire action on the original U along
the exact Cartan map and the manuscript's actual signed coordinates.
The target Cartan dictionary is exactly that of the checked signed
Čech rows; the ambient dictionary is exactly that of V76 Pointed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMNamedSixFaithfulTarget
universe u
variable {K : Type u} [Field K] [CharZero K]
local instance rawChosenAmbientWireRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ j : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv j))
variable (π : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)))
variable (reads : π ≫ originalWireSurfaceToPolynomial K = i ≫ originalRawAmbientToPolynomial K)
variable (U : Z.Modules)

def nativeD5OriginalRawChosenAmbientEndAlgEquiv (τ : K) :
    let ε := nativeD5OriginalRawChosenBundleIso C v hv read
    let T₀ := (nativeActualBundleTransportAlongIso ε).obj U
    letI : Algebra (Ambient K) (End U) := originalWireEndManuscriptAmbientAlgebra τ π U
    letI : Algebra (Ambient K) (End T₀) :=
      originalWireEndManuscriptAmbientAlgebra τ (originalSixWireProjection K) T₀
    End U ≃ₐ[Ambient K] End T₀ := by
  let ε := nativeD5OriginalRawChosenBundleIso C v hv read
  let T₀ := (nativeActualBundleTransportAlongIso ε).obj U
  letI : Algebra (Ambient K) (End U) := originalWireEndManuscriptAmbientAlgebra τ π U
  letI : Algebra (Ambient K) (End T₀) :=
    originalWireEndManuscriptAmbientAlgebra τ (originalSixWireProjection K) T₀
  exact { nativeActualTransportEndEquiv ε U with
    commutes' := fun b => nativeD5OriginalRawChosenWireEndEquiv_reads C v hv read π reads U
      (originalWireFromManuscriptAmbient τ b) }

@[simp]
theorem nativeD5OriginalRawChosenAmbientEndAlgEquiv_reads (τ : K) (x : End U) :
    nativeD5OriginalRawChosenAmbientEndAlgEquiv C v hv read π reads U τ x =
      (nativeActualBundleTransportAlongIso (nativeD5OriginalRawChosenBundleIso C v hv read)).map x := rfl

def nativeD5OriginalRawChosenCartanEndAlgEquiv :
    let ε := nativeD5OriginalRawChosenBundleIso C v hv read
    let T₀ := (nativeActualBundleTransportAlongIso ε).obj U
    letI : Algebra (OriginalParameters K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) U
    letI : Algebra (OriginalParameters K) (End T₀) :=
      nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
    End U ≃ₐ[OriginalParameters K] End T₀ := by
  let ε := nativeD5OriginalRawChosenBundleIso C v hv read
  let T₀ := (nativeActualBundleTransportAlongIso ε).obj U
  letI : Algebra (OriginalParameters K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) U
  letI : Algebra (OriginalParameters K) (End T₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
  refine { nativeActualTransportEndEquiv ε U with commutes' := ?_ }
  intro b
  change nativeActualTransportEndEquiv ε U (nativeActualGlobalEnd_scalarRingHom U (originalWireGammaCartan π b)) =
    nativeActualGlobalEnd_scalarRingHom T₀ (nativeActualContractionGammaHom (nativeD5SixToActualCartan K) b)
  rw [nativeD5SixToActualCartan_gamma_reads K]
  exact nativeD5OriginalRawChosenWireEndEquiv_reads C v hv read π reads U (originalBToSurface K b)

#print axioms nativeD5OriginalRawChosenAmbientEndAlgEquiv
#print axioms nativeD5OriginalRawChosenAmbientEndAlgEquiv_reads
#print axioms nativeD5OriginalRawChosenCartanEndAlgEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
