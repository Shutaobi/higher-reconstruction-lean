import D5ActualPublishedCompletedOriginalMarkedMatrixOnInverseFace

/-! The original inverse-face matrix acts on its own affine unit generators, including the exact published direct-image leg. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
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
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
variable (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))

theorem nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace_acts_on_original
    (s : Finset (Fin 6)) (hs : s.Nonempty)
    (x : chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) T₀) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    let η := nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
    let E := nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂
      aff₁ aff₂ j₀ p₀ s hs
    E (η.nat.app (op W) x) = η.nat.app (op W) (evalLinear W T₀ (p₀ ≫ j₀) x) := by
  let g := nativeD5PublishedCompletedToOriginalSix K c i hi
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let V := g ⁻¹ᵁ W
  let η := nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
  let j := η.pulledUnitInclusion j₀
  let h := nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ s hs
  let r : chartRing W := p₀.val.app (op W) x
  calc
    _ = j.val.app (op V) ((g.app W).hom r) :=
      congrArg (fun z : chartRing V => j.val.app (op V) z) (η.pulledProjectionOnAffine_reads W h p₀ x)
    _ = η.nat.app (op W) (j₀.val.app (op W) r) := η.pulledUnitInclusion_reads j₀ W r
    _ = _ := rfl

#print axioms nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace_acts_on_original
end HigherReconstruction.D5ActualAffine
end
