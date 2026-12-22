import D5ActualOriginalCechTotBetaTwoBoundaryComponents
import D5ActualOriginalCechTotSecondCokernelZero
import D5ActualOriginalOldSameUEndDegreeTwoSameSectionChoices

/-! A total boundary of beta is already an original signed boundary.
The original primitive represents the zero Q₂ section, so compare
it to the literal zero primitive using the existing same-section
lemma. Only actual q₀ surjectivity on original singleton windows is
used; no horizontal row vanishing or derived comparison is assumed. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoTotBetaBoundary_reflects
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (singles : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun x : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) x))
    (h : nativeD5OriginalCechTotBetaTwo K P V c ∈
      Set.range (nativeD5OriginalCechTotDifferentialOne K P V)) :
    c ∈ Set.range (nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hc, hb, hvertical⟩ :=
    nativeD5OriginalCechTotBetaTwo_boundary_components K P V w c hw
  let E := nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
  let q := cokernel.π P.2.1.f
  let z : chartSections V (cokernel P.2.1.f) := 0
  let a₀ : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 := 0
  let b₀ : NativeD5OriginalCechSectionSlots K P.1.J V 1 := 0
  let c₀ : NativeD5OriginalCechSectionSlots K E V 2 := 0
  let A := nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V
  have hq₀ : nativeD5OriginalCechCochainsOnMorphism K q V 0 a₀ = A z :=
    (map_zero (nativeD5OriginalCechCochainsOnMorphism K q V 0)).trans (map_zero A).symm
  have hq : nativeD5OriginalCechCochainsOnMorphism K q V 0 w.2 = A z :=
    (nativeD5OriginalCechSecondCokernelZero_of_vertical_zero K P V w.2 hvertical).trans
      (map_zero A).symm
  have hb₀ : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a₀ =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b₀ :=
    (map_zero (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0)).trans
      (map_zero (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1)).symm
  have hc₀ : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b₀ =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c₀ :=
    (map_zero (nativeD5OriginalCechSectionDifferential K P.1.J V 1)).trans
      (map_zero (nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2)).symm
  obtain ⟨e, he⟩ := nativeD5OriginalOldSameUEnd_degreeTwoSameSectionChoices
    K U P V z a₀ w.2 b₀ w.1 c₀ c singles hq₀ hq hb₀ hb hc₀ hc
  exact ⟨e, he.trans (sub_zero c)⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTotBetaBoundary_reflects
end HigherReconstruction.D5ActualAffine
end
