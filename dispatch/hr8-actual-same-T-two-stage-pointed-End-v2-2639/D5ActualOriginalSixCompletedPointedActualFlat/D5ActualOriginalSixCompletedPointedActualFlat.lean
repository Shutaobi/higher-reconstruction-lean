import D5ActualOriginalSixActualCompletedPointed
import HROriginalKMActualOriginalCompletionFlat

/-! The genuine original completion is flat in its exact reported
algebra dictionary. Apply that checked result to the same chosen
bundles, actual two pullback units and marked endpoint. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMActualOriginalCompletionFlat
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5OriginalSixActualCompletedPointed_of_actualFlat
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))) :=
  nativeD5OriginalSixActualCompletedPointed K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented (actualOriginalSurfaceCompletionFlat c)

#print axioms nativeD5OriginalSixActualCompletedPointed_of_actualFlat
end HigherReconstruction.D5ActualAffine
end
