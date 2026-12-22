import D5ActualOriginalSixTwoStageActualGlobalHZero
import D5ActualCechTwoStageAugmentedCompletion
import HROriginalKMActualOriginalCompletionFlat

/-! Full augmented exactness on the genuine original native
completed six-open cover, under the manuscript's originating
tilting augmentation for the same chosen bundle. Reuse its literal
arc/completion units and the proven original target flatness. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

set_option maxHeartbeats 400000 in
theorem nativeD5OriginalSixAugmentedCompleted
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))) :
    nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi T₂ point₂)
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI := actualOriginalSurfaceCompletionFlat c
  let C₁ := nativeD5FirstSixCechPullbackFromAffineUnit K c i hi T₀ T₁ η₁
    (nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η₁ aff₁)
  let C₂ := nativeD5CompletedSixCechPullbackFromAffineUnit K c i hi T₁ T₂ η₂
    (nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂)
  let P₀ := nativeD5OriginalSixLocalizedFaces K T₀ point₀
  let P₁ := nativeD5ArcSixLocalizedFaces K c T₁ point₁
  let P₂ := nativeD5CompletedSixLocalizedFaces K c i hi T₂ point₂
  exact nativeActualTwoStageAugmentedCompleted_rebase_middle C₁ C₂
    (funext (nativeD5ArcSixOrderedAtlas_inverse K c))
    (funext (nativeD5CompletedSixOrderedAtlas_inverse K c i hi))
    P₀ P₁ P₂ augmented (nativeD5OriginalSixPositiveEnd_flat K P₀)
    (nativeD5OriginalSixOrderedAtlas_cover K)
    (nativeD5ArcSixCechZeroOverlap K c T₁ point₁)
    (nativeD5CompletedSixCechZeroOverlap K c i hi T₂ point₂)

#print axioms nativeD5OriginalSixAugmentedCompleted
end HigherReconstruction.D5ActualAffine
end
