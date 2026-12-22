import D5ActualOriginalSixCechFromAffineUnits
import D5ActualOriginalSixAffineTensorApplicability
import D5ActualOriginalSixPositiveEndFlat
import D5ActualOriginalSixCechOverlapData
import D5ActualCechTwoStageMiddleRebasedGlobalHZero

/-! The two global endomorphism comparisons on the actual original
six-chart construction. Inputs are the fixed original/pulled
bundles, their actual affine units, and original tilting augmented
exactness. The middle additive complex is rebased on the genuine
surface before the completed tensor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMOriginalArcChartCompletedRings
universe u

abbrev NativeActualFlatAlong {R S : Type u} [CommRing R] [CommRing S] (a : Algebra R S) : Prop :=
  letI := a
  Module.Flat R S

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

set_option maxHeartbeats 400000 in
def nativeD5OriginalSixTwoStageGlobalHZero
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
    (flat : NativeActualFlatAlong (completedOriginalTargetAlgebra c)) :=
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI := (show Module.Flat _ _ from flat)
  let C₁ := nativeD5FirstSixCechPullbackFromAffineUnit K c i hi T₀ T₁ η₁
    (nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η₁ aff₁)
  let C₂ := nativeD5CompletedSixCechPullbackFromAffineUnit K c i hi T₁ T₂ η₂
    (nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂)
  let P₀ := nativeD5OriginalSixLocalizedFaces K T₀ point₀
  let P₁ := nativeD5ArcSixLocalizedFaces K c T₁ point₁
  let P₂ := nativeD5CompletedSixLocalizedFaces K c i hi T₂ point₂
  nativeActualTwoStageGlobalHZero_rebase_middle C₁ C₂
    (funext (nativeD5ArcSixOrderedAtlas_inverse K c))
    (funext (nativeD5CompletedSixOrderedAtlas_inverse K c i hi))
    P₀ P₁ P₂ augmented (nativeD5OriginalSixPositiveEnd_flat K P₀)
    (nativeD5OriginalSixOrderedAtlas_cover K)
    (nativeD5ArcSixCechZeroOverlap K c T₁ point₁)
    (nativeD5CompletedSixCechZeroOverlap K c i hi T₂ point₂)

#print axioms nativeD5OriginalSixTwoStageGlobalHZero
end HigherReconstruction.D5ActualAffine
end
