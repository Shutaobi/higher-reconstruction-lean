import D5ActualOriginalSixTwoStageProjectionFaceRead

/-! The old idempotent retains its actual marked expression p₀ then j₀
after the same two pullbacks, when read on the original sections. No
new global projector or scalar extension of global sections is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)

theorem nativeD5OriginalSixTwoStage_originalE0OnFace_reads
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
    (e₀ : End T₀) (mark : p₀ ≫ j₀ = e₀) (s : Finset (Fin 6)) (hs : s.Nonempty)
    (x : chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) T₀) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    let V := originalSixArcToOld K c ⁻¹ᵁ W
    let J := originalSixCompletedToArc K c i hi ⁻¹ᵁ V
    let q := nativeD5OriginalSixTwoStage_originalProjectionOnFace K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ p₀ s hs
    let j₂ := η₂.pulledUnitInclusion (η₁.pulledUnitInclusion j₀)
    j₂.val.app (op J) (q (η₂.nat.app (op V) (η₁.nat.app (op W) x))) =
      η₂.nat.app (op V) (η₁.nat.app (op W) (evalLinear W T₀ e₀ x)) := by
  let g₁ := originalSixArcToOld K c
  let g₂ := originalSixCompletedToArc K c i hi
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let V := g₁ ⁻¹ᵁ W
  let J := g₂ ⁻¹ᵁ V
  let j₁ := η₁.pulledUnitInclusion j₀
  let j₂ := η₂.pulledUnitInclusion j₁
  let r : chartRing W := p₀.val.app (op W) x
  let r₁ : chartRing V := (g₁.app W).hom r
  have old : j₀.val.app (op W) r = evalLinear W T₀ e₀ x :=
    congrArg (fun e : End T₀ => evalLinear W T₀ e x) mark
  have pRead := nativeD5OriginalSixTwoStage_originalProjectionOnFace_reads
    K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ p₀ s hs x
  calc
    _ = j₂.val.app (op J) ((g₂.app V).hom r₁) :=
      congrArg (fun z : chartRing J => j₂.val.app (op J) z) pRead
    _ = η₂.nat.app (op V) (j₁.val.app (op V) r₁) := η₂.pulledUnitInclusion_reads j₁ V r₁
    _ = η₂.nat.app (op V) (η₁.nat.app (op W) (j₀.val.app (op W) r)) :=
      congrArg (fun z : chartSections V T₁ => η₂.nat.app (op V) z)
        (η₁.pulledUnitInclusion_reads j₀ W r)
    _ = _ := congrArg (fun z : chartSections W T₀ => η₂.nat.app (op V) (η₁.nat.app (op W) z)) old

#print axioms nativeD5OriginalSixTwoStage_originalE0OnFace_reads
end HigherReconstruction.D5ActualAffine
end
