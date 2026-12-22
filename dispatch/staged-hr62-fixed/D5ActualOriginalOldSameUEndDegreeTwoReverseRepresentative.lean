import D5ActualOriginalOldSameUEndDegreeTwoReversePrimitives
import D5ActualOriginalOldSameUEndDegreeTwoTripleLift
import D5ActualOriginalOldSameUEndDegreeTwoTripleClosed

/-! An actual section of the second cokernel yields an actual closed
degree-two cochain on the original cover. The named local section
surjectivities remain explicit. This is a representative, not an
identification of cohomology or of derived global sections. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoReverseRepresentative
    (z₂ : chartSections V (cokernel P.2.1.f))
    (singletons : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun y : chartSections W P.2.1.J => (cokernel.π P.2.1.f).val.app (op W) y))
    (pairs : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun y : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) y)) :
    ∃ (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
      (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
      (c : NativeD5OriginalCechSectionSlots K
        (nativeActualMeetEndModuleSheaf
          ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2),
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
        nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂ ∧
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b ∧
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
        nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c ∧
      nativeD5OriginalCechSectionDifferential K
        (nativeActualMeetEndModuleSheaf
          ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2 c = 0 := by
  have hP := nativeD5OriginalOldSameUEnd_degreeTwoReversePrimitives K U P V z₂ singletons pairs
  obtain ⟨a, b, ha, hd, hk⟩ := hP
  have hLift := nativeD5OriginalOldSameUEnd_degreeTwoTripleLift K U P V b hk
  obtain ⟨c, hc⟩ := hLift
  have hclosed := nativeD5OriginalOldSameUEnd_degreeTwoTriple_closed K U P V b c hc
  exact ⟨a, b, c, ha, hd, hc.symm, hclosed⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoReverseRepresentative
end HigherReconstruction.D5ActualAffine
end
