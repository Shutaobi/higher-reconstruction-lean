import D5ActualOriginalChosenBundleEndMap

/-! Evaluate the already chosen actual endomorphism map on every old
endomorphism, without changing the original bundle or projector. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open Moment.Transfer.GeometryMap.Reduction
open KMOverlap.UniversalSixth
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalFirstWire HROriginalKMSixArcContraction HROriginalKMSixCompletedContraction
open HROriginalKMArcGammaTarget HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMActualOriginalCompletionFlat
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {X : Scheme.{u}} (ε : literalSixChartScheme K ≅ X) (U : X.Modules)
variable (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) ((nativeActualBundleTransportAlongIso ε).obj U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit ((nativeActualBundleTransportAlongIso ε).obj U)
    (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K ((nativeActualBundleTransportAlongIso ε).obj U) point₀)
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

set_option maxHeartbeats 400000 in
theorem nativeD5OriginalChosenBundleCompletedEnd_centralReductionRead (x : End U) :
    let T₀ := (nativeActualBundleTransportAlongIso ε).obj U
    letI a₀ : Algebra (Ambient K) (End T₀) := originalWireEndManuscriptAmbientAlgebra i
      (literalSixChartToFirst K ≫ toOriginalHypersurface K) T₀
    letI : Module (Ambient K) (End T₀) := @Algebra.toModule (Ambient K) (End T₀) _ _ a₀
    let x₀ : End T₀ := (nativeActualBundleTransportAlongIso ε).map x
    letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
    let Q := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented
    let q := Q.choose_spec.choose
    q.reduction.red (nativeD5OriginalChosenBundleCompletedEndHom K c i hi ε U T₁ T₂ η₁ η₂
        aff₁ aff₂ point₀ point₁ point₂ augmented x) =
      (1 : centralRing K) ⊗ₜ[Ambient K] x₀ := by
  let T₀ := (nativeActualBundleTransportAlongIso ε).obj U
  let Q := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented
  exact Q.choose_spec.choose_spec.2 ((nativeActualBundleTransportAlongIso ε).map x)

#print axioms nativeD5OriginalChosenBundleCompletedEnd_centralReductionRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
