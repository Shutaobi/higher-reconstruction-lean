import D5ActualPublishedCompletedOriginalAllEndMarkedSingleton
import D5ActualPublishedCompletedOriginalMarkedMatricesGlue

/-! The degree-zero image of the original free mark is the unique
existing matrix glue, with its actual two mixed-face reads. The old
positive augmented row is not used to name this image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
variable (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
local notation "A" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "σ" => nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
local notation "F" => nativeD5PublishedCompletedOriginalAllEndHZero K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point
local notation "v₀" => nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀

theorem nativeD5PublishedCompletedOriginalAllEndHZero_mark_eq_matrixGlue :
    F (p₀ ≫ j₀) =
      (nativeD5PublishedCompletedOriginalMarkedMatrices_glue K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ point).choose := by
  let m : End T := F (p₀ ≫ j₀)
  have ha : nativeActualCechOriginalAugmentation T A σ m = v₀ :=
    funext (nativeD5PublishedCompletedOriginalAllEndHZero_mark_singleton K c i hi T₀ T₁ T
      η₁ η₂ aff₁ aff₂ point j₀ p₀)
  have hf (b : Bool) :
      nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T point b
          (v₀ (nativeD5PublishedCompletedMixedZeroSlot b)) =
        evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T m := by
    rw [← ha]
    exact nativeD5PublishedCompletedV2USixth_originalAugment_face K c i hi T point m b
  let H := nativeD5PublishedCompletedOriginalMarkedMatrices_glue K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ point
  exact H.choose_spec.2 m ⟨ha, hf⟩

#print axioms nativeD5PublishedCompletedOriginalAllEndHZero_mark_eq_matrixGlue
end HigherReconstruction.D5ActualAffine
end
