import D5ActualPublishedCompletedOriginalNamedGlobalMark
import D5ActualPublishedCompletedOriginalCompositeAffineUnit
import D5ActualGlobalHZeroActsOnEqualOriginalSingleton
import D5ActualCechIsoDirectImageUnitEndRead

/-! The independently named H⁰ mark acts along the exact original
singleton unit, through the two actual inverse charts and fixed iso. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCartanBase HROriginalKMActualOriginalCompletionFlat
open scoped TensorProduct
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

theorem nativeD5PublishedCompletedOriginalNamedGlobalMark_acts_on_singleton
    (s : Intersection 6 0) (x : chartSections (nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) s) T₀) :
    let W := nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) s
    let g := nativeD5PublishedCompletedToOriginalSix K c i hi
    let η := nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
    let F := nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point augmented j₀ p₀
    evalLinear (g ⁻¹ᵁ W) T F (η.nat.app (op W) x) =
      η.nat.app (op W) (evalLinear W T₀ (p₀ ≫ j₀) x) := by
  let T₂ := nativeD5PublishedBundleAsNative K c i hi T
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (OriginalParameters K) (End T₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂
    point₀ point₁ (nativeD5PublishedCompletedFrames_on_same_native K c i hi T point)
    augmented (actualOriginalSurfaceCompletionFlat c)
  let e₀ : End T₀ := p₀ ≫ j₀
  let e₁ : End T₁ := H.1.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] e₀)
  let e₂ := nativeD5PublishedCompletedOriginalNativeGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point augmented j₀ p₀
  let W := nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) s
  let V := originalSixArcToOld K c ⁻¹ᵁ W
  let J := originalSixCompletedToArc K c i hi ⁻¹ᵁ V
  let y : chartSections V T₁ := η₁.nat.app (op W) x
  let z : chartSections J T₂ := η₂.nat.app (op V) y
  let ε := nativeToPublishedIndependentCompleted K c i hi
  let u := nativeActualModuleDirectImageSectionUnit ε.inv T
  have h₁ := H.1.ringIso_one_tmul_acts_on_actual_inverse_section e₀ s x
  have h₂ := H.2.ringIso_one_tmul_acts_on_equal_original_singleton e₁ s V
    (nativeD5ArcFiniteFace_actualInverse K c s.val) y
  exact (nativeActualDirectImageSectionUnit_reads_recoveredEnd ε T e₂ J z).trans
    (congrArg (fun v : chartSections J T₂ => u.nat.app (op J) v)
      (h₂.trans (congrArg (fun v : chartSections V T₁ => η₂.nat.app (op V) v) h₁)))

#print axioms nativeD5PublishedCompletedOriginalNamedGlobalMark_acts_on_singleton
end HigherReconstruction.D5ActualAffine
end
