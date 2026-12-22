import D5ActualOriginalFirstSixPulledMark
import D5ActualOriginalCompletedSixPulledMark

/-! Carry the original free vertex through the two successive actual
inverse covers. The second projection uses the first pulled projection
of exactly the same original splitting. Both values are computed by the
two given global H⁰ comparisons, with distinct middle scalar rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCartanBase
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSix_pulledOriginalMark_twice
    {T₀ : (literalSixChartScheme K).Modules} {T₁ : (originalSixArcGlued K c).Modules}
    {T₂ : (originalSixCompletedGlued K c i hi).Modules}
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (h₁ : ∀ s : Finset (Fin 6), s.Nonempty → η₁.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s))
    (h₂ : ∀ s : Finset (Fin 6), s.Nonempty → η₂.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a)) :
    letI := originalWireArcDiskAlgebra c
    letI := completedOriginalTargetAlgebra c
    ∀ {P₀ : NativeActualCechLocalizedFaces (nativeD5OriginalSixOrderedAtlas K) T₀}
      {P₁ : NativeActualCechLocalizedFaces (nativeD5ArcSixOrderedAtlas K c) T₁}
      (H₁ : NativeActualGlobalHZeroWithRead (nativeD5FirstSixCechPullbackFromAffineUnit K c i hi T₀ T₁ η₁ h₁) P₀)
      (H₂ : NativeActualGlobalHZeroWithRead (nativeD5CompletedSixCechPullbackFromAffineUnit K c i hi T₁ T₂ η₂ h₂) P₁)
      (j : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
      (p : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
      (e : End T₀) (_split : j ≫ p = 𝟙 _) (_mark : p ≫ j = e),
      letI : Algebra (OriginalParameters K) (End T₀) :=
        nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
      letI : Algebra (Surface c) (End T₁) :=
        nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
      let j₁ := η₁.pulledUnitInclusion j
      let j₂ := η₂.pulledUnitInclusion j₁
      let e₁ := H₁.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] e)
      let e₂ := H₂.ringIso ((1 : Local.BaseRing c) ⊗ₜ[Surface c] e₁)
      ∃ (p₁ : T₁ ⟶ nativeStructureModule (originalSixArcGlued K c))
        (p₂ : T₂ ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi)),
        j₁ ≫ p₁ = 𝟙 _ ∧ p₁ ≫ j₁ = e₁ ∧ j₂ ≫ p₂ = 𝟙 _ ∧ p₂ ≫ j₂ = e₂ := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  intro P₀ P₁ H₁ H₂ j p e split mark
  letI : Algebra (OriginalParameters K) (End T₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
  obtain ⟨p₁, s₁, m₁⟩ := nativeD5FirstSix_pulledOriginalMark K c i hi η₁ h₁ point₁ H₁ j p e split mark
  let j₁ := η₁.pulledUnitInclusion j
  let e₁ := H₁.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] e)
  obtain ⟨p₂, s₂, m₂⟩ := nativeD5CompletedSix_pulledOriginalMark K c i hi η₂ h₂ point₂ H₂ j₁ p₁ e₁ s₁ m₁
  exact ⟨p₁, p₂, s₁, m₁, s₂, m₂⟩

#print axioms nativeD5OriginalSix_pulledOriginalMark_twice
end HigherReconstruction.D5ActualAffine
end
