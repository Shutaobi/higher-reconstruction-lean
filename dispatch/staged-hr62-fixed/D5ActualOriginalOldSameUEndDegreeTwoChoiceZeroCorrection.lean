import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! Round the actual Q₁ zero-cochain through q₀ on the original
singletons. Local section surjectivity is an explicit input, including
when the cover is restricted to an arbitrary open V. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoChoiceZeroCorrection
    (u₁ : NativeD5OriginalCechSectionSlots K (cokernel P.1.f) V 0)
    (singles : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun x : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) x)) :
    ∃ t : NativeD5OriginalCechSectionSlots K P.1.J V 0,
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 0 t = u₁ ∧
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t =
        nativeD5OriginalCechCochainsOnMorphism K P.2.1.f V 0 u₁ := by
  have lift (s : Intersection 6 0) :
      ∃ x : NativeD5OriginalCechSectionCoefficient K P.1.J V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K (cokernel.π P.1.f) V s.val x = u₁ s := by
    obtain ⟨x, hx⟩ := singles s (u₁ s)
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K (cokernel.π P.1.f)
      V s.val x).trans hx⟩
  choose t h using lift
  have ht : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 0 t = u₁ :=
    funext h
  refine ⟨t, ht, ?_⟩
  exact (nativeD5OriginalCechCochainsOnMorphism_comp K V (cokernel.π P.1.f) P.2.1.f 0 t).trans
    (congrArg (fun x : NativeD5OriginalCechSectionSlots K (cokernel P.1.f) V 0 =>
      nativeD5OriginalCechCochainsOnMorphism K P.2.1.f V 0 x) ht)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoChoiceZeroCorrection
end HigherReconstruction.D5ActualAffine
end
