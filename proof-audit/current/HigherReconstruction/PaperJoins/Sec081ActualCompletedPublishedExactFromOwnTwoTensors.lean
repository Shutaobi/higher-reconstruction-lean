import HigherReconstruction.PaperJoins.Sec081ActualTwoStageFullAugmentedCechFlat
import D5ActualOriginalSixTwoStageActualGlobalHZero
import D5ActualPublishedCompletedAugmentedSameBundle
import D5ActualCechSignedTraceComparison
import HROriginalKMActualOriginalCompletionFlat
import HROriginalKMPublishedIndependentCompleted

/-! Retain the full signed augmented Čech row on the literal completed
Karmazyn pullback. Then use the actual inverse comparison isomorphism
over the same completed base to transport this row to the independent
published six-chart cover. The native and published pointwise splittings
are allowed to be the actual independently supplied ones, on the same
bundle; no equality between choices of frames is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMSixCompletedContraction HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMActualOriginalCompletionFlat
open HROriginalPublishedIndependentCompleted
open HROriginalKMNamedSixFaithfulTarget HROriginalFirstWire
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSixTwoStageFullAugmented81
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
  letI := (show Module.Flat _ _ from actualOriginalSurfaceCompletionFlat c)
  let C₁ := nativeD5FirstSixCechPullbackFromAffineUnit K c i hi T₀ T₁ η₁
    (nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η₁ aff₁)
  let C₂ := nativeD5CompletedSixCechPullbackFromAffineUnit K c i hi T₁ T₂ η₂
    (nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂)
  let P₀ := nativeD5OriginalSixLocalizedFaces K T₀ point₀
  let P₁ := nativeD5ArcSixLocalizedFaces K c T₁ point₁
  let P₂ := nativeD5CompletedSixLocalizedFaces K c i hi T₂ point₂
  exact nativeActualTwoStageOriginalAugmented_rebase_middle81 C₁ C₂
    (funext (nativeD5ArcSixOrderedAtlas_inverse K c))
    (funext (nativeD5CompletedSixOrderedAtlas_inverse K c i hi))
    P₀ P₁ P₂ augmented (nativeD5OriginalSixPositiveEnd_flat K P₀)
    (nativeD5OriginalSixOrderedAtlas_cover K)
    (nativeD5ArcSixCechZeroOverlap K c T₁ point₁)
    (nativeD5CompletedSixCechZeroOverlap K c i hi T₂ point₂)

section ActualExact
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
variable {B : Type u} [CommRing B]
variable (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))

theorem nativeActualSignedEndPositiveExactFromAugmented81
    (augmented : nativeActualOriginalAugmentedRow P a) :
    ∀ n : ℕ, Function.Exact (P.signedEndDelta a n) (P.signedEndDelta a (n+1)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let r := (P.nonemptyRestrictions a).asStrict.edges
  have row : Augmented (nativeActualCechOriginalAugmentation T U a).toLinearMap
      (delta r 0) (fun n => delta r (n+1)) := augmented
  intro n
  cases n with
  | zero => exact row.one
  | succ n => exact row.higher n
end ActualExact

theorem nativeD5PublishedCompletedAugmentedAndEndExactFromOwnTwoTensors81
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (pointN : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (pointP : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))) :
    let P := nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) pointN
    let aN := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
    let aP := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    (∀ n : ℕ, Function.Exact (P.signedEndDelta aN n) (P.signedEndDelta aN (n+1))) ∧
      nativeActualOriginalAugmentedRow (nativeD5PublishedCompletedCechFaces K c i hi T pointP) aP := by
  let P := nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) pointN
  let aN := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
  have native := nativeD5OriginalSixTwoStageFullAugmented81 K c i hi T₀ T₁
    (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₀ point₁ pointN augmented
  refine ⟨nativeActualSignedEndPositiveExactFromAugmented81 P aN native,?_⟩
  exact nativeD5PublishedCompletedAugmented_of_same_native K c i hi T pointP pointN native

#print axioms nativeD5OriginalSixTwoStageFullAugmented81
#print axioms nativeActualSignedEndPositiveExactFromAugmented81
#print axioms nativeD5PublishedCompletedAugmentedAndEndExactFromOwnTwoTensors81
end HigherReconstruction.D5ActualAffine
end
