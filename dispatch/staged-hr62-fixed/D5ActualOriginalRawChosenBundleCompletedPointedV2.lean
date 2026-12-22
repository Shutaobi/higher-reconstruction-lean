import D5ActualOriginalRawChosenBundleEndMap
import D5ActualOriginalRawChosenEndCartanAmbient
import D5ActualPointedReindexOriginal

/-! The completed specialization is now pointed on the literal
endomorphism algebra of the chosen bundle U on the independently
described original raw graph, not a surrogate old End on the native
cover. The exact ring map is the previously verified displayed map.
The underlying geometry, input U, local pullback data and augmented
Čech exactness remain the stated genuine hypotheses. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open Moment.Transfer.GeometryMap.Reduction
open KMOverlap.UniversalSixth
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMNamedSixFaithfulTarget
open HROriginalKMOriginalArcChartCompletedRings
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i₀ : K) (hi : i₀ ^ 2 = -1)
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ j : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv j))
variable (π : Z ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K))) (U : Z.Modules)
variable (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i₀ hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) ((nativeActualBundleTransportAlongIso (nativeD5OriginalRawChosenBundleIso C v hv read)).obj U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i₀ hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit ((nativeActualBundleTransportAlongIso (nativeD5OriginalRawChosenBundleIso C v hv read)).obj U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i₀ hi a))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K ((nativeActualBundleTransportAlongIso (nativeD5OriginalRawChosenBundleIso C v hv read)).obj U) point₀)
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

set_option maxHeartbeats 450000 in
def nativeD5OriginalRawChosenBundleCompletedPointed
    (reads : π ≫ originalWireSurfaceToPolynomial K = i ≫ originalRawAmbientToPolynomial K) :
    letI : Algebra (Ambient K) (End U) := originalWireEndManuscriptAmbientAlgebra i₀ π U
    letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i₀ hi)) T₂
    ChartLift.Pointed (Ambient K) (timeMap c)
      (nativeD5OriginalRawChosenBundleCompletedEndHom K c i₀ hi C v hv read U T₁ T₂
        η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented) := by
  let T₀ := (nativeActualBundleTransportAlongIso (nativeD5OriginalRawChosenBundleIso C v hv read)).obj U
  letI : Algebra (Ambient K) (End U) := originalWireEndManuscriptAmbientAlgebra i₀ π U
  letI : Algebra (Ambient K) (End T₀) :=
    originalWireEndManuscriptAmbientAlgebra i₀ (originalSixWireProjection K) T₀
  letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixCompletedContraction K c i₀ hi)) T₂
  let F : End U ≃ₐ[Ambient K] End T₀ :=
    nativeD5OriginalRawChosenAmbientEndAlgEquiv C v hv read π reads U i₀
  let Q := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i₀ hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented
  exact Q.choose_spec.choose.reindexOriginal F

#print axioms nativeD5OriginalRawChosenBundleCompletedPointed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
