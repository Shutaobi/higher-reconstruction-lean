import D5ActualOriginalSixAffineTensorApplicability
import D5ActualRelativeAffineUnitAlongComposite

/-! The composite of the same two original section units is the actual
affine tensor comparison on each nonempty original face. The middle
open is the certified inverse face on the existing arc atlas. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)

theorem nativeD5OriginalSixTwoStage_affineUnit_on_nonemptyFace
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    (η₁.alongComposite η₂).IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) := by
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  have h₁ := nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η₁ aff₁ s hs
  have h₂ : η₂.IsActualAffineBaseChange (originalSixArcToOld K c ⁻¹ᵁ W) :=
    Eq.mpr (congrArg (fun V : (originalSixArcGlued K c).Opens => η₂.IsActualAffineBaseChange V)
      (nativeD5ArcFiniteFace_actualInverse K c s))
      (nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂ s hs)
  exact η₁.alongComposite_isActualAffineBaseChange η₂ W h₁ h₂

#print axioms nativeD5OriginalSixTwoStage_affineUnit_on_nonemptyFace
end HigherReconstruction.D5ActualAffine
end
