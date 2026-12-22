import D5ActualOriginalSixTwoStageActualGlobalHZero
import D5ActualOriginalFirstSixGlobalEndWireReads
import D5ActualOriginalRelativeArcEndFinite
import HROriginalKMActualOriginalCompletionFlat
import HROriginalKMSixArcWireCartesian
import Mathlib.RingTheory.TensorProduct.Finite

/-! Finiteness of the specified original End over its original
contraction ring propagates through the actual two comparisons.
The completed finite algebra is the very same End, and the first
extension uses its actual Surface(c) scalar, not the smaller disk. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMSixArcWireCartesian
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat HROriginalKMArcEndScalar
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local notation "W₀" => HROriginalWireBase.Surface K

theorem nativeD5OriginalSixActualCompletedEnd_finite_of_original_wire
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
    (finite :
      letI : Algebra W₀ (End T₀) := nativeActualGlobalEndBaseAlgebra
        (nativeActualContractionGammaHom (literalSixChartToFirst K ≫ toOriginalHypersurface K)) T₀
      Module.Finite W₀ (End T₀)) :
    letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
    Module.Finite (Local.BaseRing c) (End T₂) := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂
    point₀ point₁ point₂ augmented (actualOriginalSurfaceCompletionFlat c)
  let F₁ := nativeD5FirstArcHZeroOverWireReads K c i hi point₁ H.1
  letI : Module.Finite (Surface c) (End T₁) := nativeActualOriginalArcEnd_finite c i hi
    (literalSixChartToFirst K ≫ toOriginalHypersurface K) (originalSixArcContraction K c i hi)
    (originalSixArcToOld K c) (originalSixArc_global_cartesian_over_wire K c i hi).w T₀ T₁ F₁.ringIso F₁.reads finite
  letI : Module.Finite (Local.BaseRing c) (Local.BaseRing c ⊗[Surface c] End T₁) := inferInstance
  exact Module.Finite.of_surjective H.2.ringIso.toLinearMap H.2.ringIso.surjective

#print axioms nativeD5OriginalSixActualCompletedEnd_finite_of_original_wire
end HigherReconstruction.D5ActualAffine
end
