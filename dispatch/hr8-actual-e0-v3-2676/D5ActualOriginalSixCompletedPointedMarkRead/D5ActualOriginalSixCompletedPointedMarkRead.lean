import D5ActualOriginalSixActualCompletedPointed
import D5ActualOriginalSixTwoPulledMarks
import D5ActualOriginalSixWireReadsOneTmul

/-! The actual pointed End map sends the given old free vertex to
the projector for the same old O-summand, pulled twice. The target
projector is produced by the actual section units and the verified
same-cover H⁰ maps; it is not an extra target marking. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMOriginalArcChartCompletedRings
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSixActualCompletedPointed_reads_original_mark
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
    (flat : NativeActualFlatAlong (completedOriginalTargetAlgebra c))
    (j : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
    (e₀ : End T₀) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    let pointed := nativeD5OriginalSixActualCompletedPointed K c i hi T₀ T₁ T₂ η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented flat
    let j₁ := η₁.pulledUnitInclusion j
    let j₂ := η₂.pulledUnitInclusion j₁
    ∃ (p₁ : T₁ ⟶ nativeStructureModule (originalSixArcGlued K c))
      (p₂ : T₂ ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi)),
      j₁ ≫ p₁ = 𝟙 _ ∧ j₂ ≫ p₂ = 𝟙 _ ∧ p₂ ≫ j₂ = pointed.choose e₀ := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) (End T₁) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  let h₁ := nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η₁ aff₁
  let h₂ := nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented flat
  let pointed := nativeD5OriginalSixActualCompletedPointed K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented flat
  obtain ⟨p₁, p₂, s₁, _m₁, s₂, m₂⟩ :=
    nativeD5OriginalSix_pulledOriginalMark_twice K c i hi η₁ η₂ h₁ h₂ point₁ point₂ H.1 H.2 j p e₀ split mark
  have sameFirst := nativeD5FirstArcHZeroOverWireReads_one_tmul K c i hi point₁ H.1 e₀
  have read := pointed.choose_spec.choose_spec.1 e₀
  have sameCompleted := congrArg (fun z : End T₁ =>
    H.2.ringIso ((1 : Local.BaseRing c) ⊗ₜ[Surface c] z)) sameFirst.symm
  exact ⟨p₁, p₂, s₁, s₂, m₂.trans (sameCompleted.trans read.symm)⟩

#print axioms nativeD5OriginalSixActualCompletedPointed_reads_original_mark
end HigherReconstruction.D5ActualAffine
end
