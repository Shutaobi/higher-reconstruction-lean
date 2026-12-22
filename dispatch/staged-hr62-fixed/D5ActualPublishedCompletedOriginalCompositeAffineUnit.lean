import D5ActualPublishedCompletedOriginalInverseFaces
import D5ActualPublishedCompletedIsoCechFixture
import D5ActualOriginalSixTwoStageAffineUnitFace

/-! Carry the exact same two original section units to the published
completed bundle by its fixed comparison iso. The extra leg is the
verified direct-image unit along that iso, not another choice of T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))

abbrev nativeD5PublishedCompletedOriginalSectionUnit :
    NativeActualRelativeSectionUnit (nativeD5PublishedCompletedToOriginalSix K c i hi) T₀ T :=
  (η₁.alongComposite η₂).alongComposite
    (nativeActualModuleDirectImageSectionUnit (nativeToPublishedIndependentCompleted K c i hi).inv T)

theorem nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    (nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂).IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) := by
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let ε := nativeToPublishedIndependentCompleted K c i hi
  let V := (originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c) ⁻¹ᵁ W
  exact (η₁.alongComposite η₂).alongComposite_isActualAffineBaseChange
    (nativeActualModuleDirectImageSectionUnit ε.inv T) W
    (nativeD5OriginalSixTwoStage_affineUnit_on_nonemptyFace K c i hi T₀ T₁
      (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ s hs)
    (nativeActualModuleDirectImageSectionUnit_isoBaseChange ε T V)

#print axioms nativeD5PublishedCompletedOriginalSectionUnit
#print axioms nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace
end HigherReconstruction.D5ActualAffine
end
