import D5ActualPublishedCompletedAugmentedSameBundle
import D5ActualOriginalSixAugmentedCompleted

/-! The actual completed augmented row now comes from the
manuscript's single original tilting row, its same arc and completion
section units, and the actual comparison with the independent
published model. No additional assumed completed oldAug remains. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedAugmented_from_originalChoice
    (T₀ : (literalSixChartScheme K).Modules)
    (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (publishedIndependentCompleted K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T₂))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂N : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T₂)
      (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (original : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))) :
    nativeActualOriginalAugmentedRow (nativeD5PublishedCompletedCechFaces K c i hi T₂ point₂)
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) :=
  nativeD5PublishedCompletedAugmented_of_same_native K c i hi T₂ point₂ point₂N
    (nativeD5OriginalSixAugmentedCompleted K c i hi T₀ T₁ (nativeD5PublishedBundleAsNative K c i hi T₂)
      η₁ η₂ aff₁ aff₂ point₀ point₁ point₂N original)

#print axioms nativeD5PublishedCompletedAugmented_from_originalChoice
end HigherReconstruction.D5ActualAffine
end
