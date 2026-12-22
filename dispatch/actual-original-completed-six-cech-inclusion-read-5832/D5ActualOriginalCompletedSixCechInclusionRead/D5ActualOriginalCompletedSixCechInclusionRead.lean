import D5ActualOriginalSixCechFromAffineUnits
import D5ActualOriginalSixAffineTensorApplicability
import D5ActualCechPullbackInclusionFromAffineUnit

/-! The actual second, adic chart fixture reads the pullback of the
first arc inclusion already induced by the original j₀. The affine
tensor input is for the same η₂, not for an unrelated completed bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedSixCech_originalInclusion_reads
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₂ : η₂.AffineLocalTensorInput)
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (s : Finset (Fin 6)) (hs : s.Nonempty)
    (r : chartRing (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s)) :
    letI := completedOriginalTargetAlgebra c
    let g := originalSixCompletedToArc K c i hi
    let W := nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s
    let h := nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂
    let C := nativeD5CompletedSixCechPullbackFromAffineUnit K c i hi T₁ T₂ η₂ h
    let j₁ := η₁.pulledUnitInclusion j₀
    (η₂.pulledUnitInclusion j₁).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) =
      (C.pullSection s hs).sections (j₁.val.app (op W) r) := by
  letI := completedOriginalTargetAlgebra c
  exact NativeActualCechPullbackData.ofAffineUnit_reads_pulledInclusion η₂
    (nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂)
    (nativeD5CompletedSixFiniteOuterRingSquare K c i hi) (η₁.pulledUnitInclusion j₀) s hs r

#print axioms nativeD5CompletedSixCech_originalInclusion_reads
end HigherReconstruction.D5ActualAffine
end
