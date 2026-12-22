import D5ActualPublishedCompletedOriginalMarkedMatrixGeneratorRead
import D5ActualPublishedCompletedOriginalNamedGlobalMarkSingletonRead

/-! Extend the two generator identities along the same actual affine unit on an original singleton. This is local, not a gluing or comparison of augmented rows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
open HROriginalKMOriginalCartanBase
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

private theorem publishedOriginalNamedSingleton_nonempty (s : Intersection 6 0) : s.val.Nonempty :=
  Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)

theorem nativeD5PublishedCompletedOriginalNamedGlobalMark_eq_inverseSingletonMatrix
    (s : Intersection 6 0) :
    let W := nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) s
    let g := nativeD5PublishedCompletedToOriginalSix K c i hi
    let F := nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point augmented j₀ p₀
    evalLinear (g ⁻¹ᵁ W) T F =
      nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
        j₀ p₀ s.val (publishedOriginalNamedSingleton_nonempty s) := by
  let W := nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) s
  let g := nativeD5PublishedCompletedToOriginalSix K c i hi
  let V := g ⁻¹ᵁ W
  let η := nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
  let F := nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point augmented j₀ p₀
  let hs := publishedOriginalNamedSingleton_nonempty s
  have hb : η.IsActualAffineBaseChange W :=
    nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ s.val hs
  let R : CommRingCat.{u} := (literalSixChartScheme K).presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections V T) := Module.compHom (chartSections V T) (g.app W).hom
  letI : IsScalarTower R D (chartSections V T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hc : IsBaseChange D (η.sectionAt W) := hb
  let f : Module.End D (chartSections V T) := evalLinear V T F
  let E : Module.End D (chartSections V T) :=
    nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ s.val hs
  refine hc.algHom_ext f E ?_
  intro x
  exact (nativeD5PublishedCompletedOriginalNamedGlobalMark_acts_on_singleton K c i hi T₀ T₁ T η₁ η₂
    aff₁ aff₂ point₀ point₁ point augmented j₀ p₀ s x).trans
      (nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace_acts_on_original K c i hi T₀ T₁ T η₁ η₂
        aff₁ aff₂ j₀ p₀ s.val hs x).symm

#print axioms nativeD5PublishedCompletedOriginalNamedGlobalMark_eq_inverseSingletonMatrix
end HigherReconstruction.D5ActualAffine
end
