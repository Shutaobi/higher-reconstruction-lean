import D5ActualOriginalOldSameUEndDegreeTwoSingletonDifferenceLift
import D5ActualOriginalOldSameUEndDegreeTwoChoiceZeroCorrection
import D5ActualOriginalOldSameUEndDegreeTwoChoiceBoundary

/-! For the same actual Q₂ section, two reverse representatives on the
same ordered cover differ by an actual degree-one boundary. Only
singleton section surjectivity for the first cokernel is additionally
required; the theorem does not assert it on an arbitrary open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoSameSectionChoices
    (z₂ : chartSections V (cokernel P.2.1.f))
    (a a' : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (b b' : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (c c' : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (singles : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun x : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) x))
    (ha : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂)
    (ha' : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a' =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂)
    (hb : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b)
    (hb' : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a' =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b')
    (hc : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c)
    (hc' : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b' =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c') :
    ∃ e : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1,
      nativeD5OriginalCechSectionDifferential K
        (nativeActualMeetEndModuleSheaf
          ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1 e =
          c' - c := by
  have hU := nativeD5OriginalOldSameUEnd_degreeTwoSingletonDifferenceLift K U P V z₂ a a' ha ha'
  obtain ⟨u₁, hu₁⟩ := hU
  have hT := nativeD5OriginalOldSameUEnd_degreeTwoChoiceZeroCorrection K U P V u₁ singles
  obtain ⟨t, _, ht⟩ := hT
  have hread : nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t = a' - a :=
    ht.trans hu₁
  have hk := nativeD5OriginalOldSameUEnd_degreeTwoChoicePairDifferenceKilled
    K U P V a a' b b' t hb hb' hread
  exact nativeD5OriginalOldSameUEnd_degreeTwoChoiceBoundary K U P V b b' c c' t hc hc' hk

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSameSectionChoices
end HigherReconstruction.D5ActualAffine
end
