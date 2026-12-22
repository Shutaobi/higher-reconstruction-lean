import D5ActualOriginalSixCompletedPointedMarkRead
import D5ActualOriginalSixCompletedPointedActualFlat
import D5ActualStructureModuleUnitNormalization
import D5ActualOpenSpecSectionIso
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! On any actual completed chart section, the distinguished word
is the image of the original e₀ under the same pointed End map.
The actual pulled projection reads it as 1 in the genuine chart
residue field. In particular this applies on the original closed
fiber without declaring a general chart point's residue field K. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMActualOriginalCompletionFlat
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSixActualCompletedPointed_residue_reads_original_mark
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
    (j : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
    (e₀ : End T₀) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    let pointed := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented
    let j₂ := η₂.pulledUnitInclusion (η₁.pulledUnitInclusion j)
    ∃ p₂ : T₂ ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi),
      j₂ ≫ p₂ = 𝟙 _ ∧ p₂ ≫ j₂ = pointed.choose e₀ ∧
      ∀ (A : CommRingCat.{u}) (κ : Spec A ⟶ originalSixCompletedGlued K c i hi)
          [IsOpenImmersion κ] (x : PrimeSpectrum A),
        let W := κ.opensRange
        algebraMap A x.asIdeal.ResidueField ((nativeActualOpenSpecSectionIso κ).hom
          (p₂.val.app (op W) (evalLinear W T₂ (pointed.choose e₀)
            (j₂.val.app (op W) (1 : chartRing W))))) = 1 := by
  let pointed := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented
  let j₂ := η₂.pulledUnitInclusion (η₁.pulledUnitInclusion j)
  obtain ⟨_p₁, p₂, _s₁, s₂, m₂⟩ :=
    nativeD5OriginalSixActualCompletedPointed_reads_original_mark K c i hi T₀ T₁ T₂ η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented (actualOriginalSurfaceCompletionFlat c) j p e₀ split mark
  have same : p₂ ≫ j₂ = pointed.choose e₀ := m₂
  refine ⟨p₂, s₂, same, ?_⟩
  intro A κ _ x
  let W := κ.opensRange
  have hm : p₂.val.app (op W) (evalLinear W T₂ (pointed.choose e₀)
      (j₂.val.app (op W) (1 : chartRing W))) = (1 : chartRing W) := by
    rw [← same]
    change p₂.val.app (op W) (j₂.val.app (op W)
      (p₂.val.app (op W) (j₂.val.app (op W) (1 : chartRing W)))) = (1 : chartRing W)
    simp only [nativeStructureModule_actualSplit_unit T₂ j₂ p₂ s₂ W]
  let q : chartRing W →+* x.asIdeal.ResidueField :=
    (algebraMap A x.asIdeal.ResidueField).comp (nativeActualOpenSpecSectionIso κ).hom.hom
  change q (p₂.val.app (op W) (evalLinear W T₂ (pointed.choose e₀)
    (j₂.val.app (op W) (1 : chartRing W)))) = 1
  exact (congrArg q hm).trans (map_one q)

#print axioms nativeD5OriginalSixActualCompletedPointed_residue_reads_original_mark
end HigherReconstruction.D5ActualAffine
end
