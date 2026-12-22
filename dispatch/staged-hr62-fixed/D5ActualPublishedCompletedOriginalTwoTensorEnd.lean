import D5ActualPublishedCompletedOriginalNamedGlobalMark

/-! The two existing Cartan/disk and Surface/completion H⁰
isomorphisms, applied to an arbitrary endomorphism of the same old T₀.
The old augmented row is an explicit input exactly as in 2635. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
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

def nativeD5PublishedCompletedOriginalNativeTwoTensorEnd (f : End T₀) :
    End (nativeD5PublishedBundleAsNative K c i hi T) := by
  let T₂ := nativeD5PublishedBundleAsNative K c i hi T
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (OriginalParameters K) (End T₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂
    point₀ point₁ (nativeD5PublishedCompletedFrames_on_same_native K c i hi T point)
    augmented (actualOriginalSurfaceCompletionFlat c)
  let f₁ : End T₁ := H.1.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] f)
  exact H.2.ringIso ((1 : Local.BaseRing c) ⊗ₜ[Surface c] f₁)

def nativeD5PublishedCompletedOriginalTwoTensorEnd (f : End T₀) : End T :=
  (nativeActualTransportEndEquiv (nativeToPublishedIndependentCompleted K c i hi) T).symm
    (nativeD5PublishedCompletedOriginalNativeTwoTensorEnd K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point augmented f)

theorem nativeD5PublishedCompletedOriginalTwoTensorEnd_mark
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K)) :
    nativeD5PublishedCompletedOriginalTwoTensorEnd K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point augmented (p₀ ≫ j₀) =
    nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point augmented j₀ p₀ := rfl

#print axioms nativeD5PublishedCompletedOriginalNativeTwoTensorEnd
#print axioms nativeD5PublishedCompletedOriginalTwoTensorEnd_mark
end HigherReconstruction.D5ActualAffine
end
