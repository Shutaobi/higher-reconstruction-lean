import D5ActualOriginalOldSameUEndCokernelWitness
import D5ActualOriginalCechCokernelFromLocalSections

/-! Assemble the exact ordinary inverse witness for the same chosen-old
End sheaf. The input is only surjectivity of the localized quotient
section maps on its literal singleton windows, not derived vanishing. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalOldSameUEnd_closedWitness_of_localSections
    {I : (literalSixChartScheme K).Modules} (j : nativeActualMeetEndModuleSheaf
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ⟶ I) [Mono j]
    (z : chartSections ⊤ (cokernel j))
    (surj : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K ⊤ s.val
      Function.Surjective (fun x : chartSections W I => (cokernel.π j).val.app (op W) x)) :
    let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
    let E := nativeActualMeetEndModuleSheaf T
    ∃ (b : NativeD5OriginalCechSectionSlots K I ⊤ 0) (c : NativeD5OriginalCechSectionSlots K E ⊤ 1),
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) ⊤ 0 b =
          nativeD5OriginalCechSectionAugmentation K (cokernel j) ⊤ z ∧
        nativeD5OriginalCechCochainsOnMorphism K j ⊤ 1 c =
          nativeD5OriginalCechSectionDifferential K I ⊤ 0 b ∧
        nativeD5OriginalCechSectionDifferential K E ⊤ 1 c = 0 := by
  obtain ⟨b, hb⟩ := nativeD5OriginalCechCokernelSingletonLifts_of_localSections K j ⊤ z surj
  obtain ⟨c, hc, hz⟩ := nativeD5OriginalOldSameUEnd_cokernelSingletonLifts_closed K U I j z b hb
  exact ⟨b, c, hb, hc, hz⟩

#print axioms nativeD5OriginalOldSameUEnd_closedWitness_of_localSections
end HigherReconstruction.D5ActualAffine
end
