import D5ActualPublishedCompletedOriginalNamedGlobalMarkInverseSingleton
import D5ActualPublishedCompletedOriginalAugmentationInverseSingleton
import D5ActualPublishedCompletedOriginalAugmentUniqueOfSingletons
import D5ActualPublishedCompletedOriginalMarkedZeroCochain

/-! The independently named original End element is the unique degree-zero glue of the actual published marked matrices. The original augmented row used to name that element remains explicit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
variable (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
variable (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))

theorem nativeD5PublishedCompletedOriginalNamedGlobalMark_is_unique_glue :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    let F := nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point augmented j₀ p₀
    let v := nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
    ∀ f : End T,
      (nativeActualCechOriginalAugmentation T A a f = v ∧
        ∀ b, nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T point b
            (v (nativeD5PublishedCompletedMixedZeroSlot b)) =
          evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T f) ↔
      f = F := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  let F := nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point augmented j₀ p₀
  let v := nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
  have slot (s : Intersection 6 0) : nativeActualCechOriginalAugmentation T A a F s = v s :=
    (nativeD5PublishedCompletedOriginalAugmentSingleton_eq_matrix_iff_inverse K c i hi T₀ T₁ T η₁ η₂
      aff₁ aff₂ j₀ p₀ F s).mpr
      (nativeD5PublishedCompletedOriginalNamedGlobalMark_eq_inverseSingletonMatrix K c i hi T₀ T₁ T η₁ η₂
        aff₁ aff₂ point₀ point₁ point augmented j₀ p₀ s)
  exact nativeD5PublishedCompletedOriginalAugment_unique_of_singletons K c i hi T point F v slot
    (nativeD5PublishedCompletedOriginalMarkedZeroCochain_closed K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ point)

#print axioms nativeD5PublishedCompletedOriginalNamedGlobalMark_is_unique_glue
end HigherReconstruction.D5ActualAffine
end
