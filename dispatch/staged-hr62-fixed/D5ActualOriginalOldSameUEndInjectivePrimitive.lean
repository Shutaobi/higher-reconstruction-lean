import D5ActualOriginalCechPrimitiveVerticalGlue
import D5ActualNamedOldClosureIndependentCartan
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The literal forward ordinary witness for the same old U. The
positive-exactness input is on the given actual injective coefficient
sheaf of a presentation of E₀, not on E₀ or on the old U. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

local notation "E₀" => nativeActualMeetEndModuleSheaf
  ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
local notation "W₀" => (⊤ : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_primitiveAndQuotient_of_injectiveExact
    (P : InjectivePresentation E₀)
    (injectiveExact : Function.Exact (nativeD5OriginalCechSectionDifferential K P.J W₀ 0)
        (nativeD5OriginalCechSectionDifferential K P.J W₀ 1))
    (c : NativeD5OriginalCechSectionSlots K E₀ W₀ 1)
    (hc : nativeD5OriginalCechSectionDifferential K E₀ W₀ 1 c = 0) :
    ∃ b : NativeD5OriginalCechSectionSlots K P.J W₀ 0,
      nativeD5OriginalCechSectionDifferential K P.J W₀ 0 b =
          nativeD5OriginalCechCochainsOnMorphism K P.f W₀ 1 c ∧
        ∃! z : chartSections W₀ (cokernel P.f),
          nativeD5OriginalCechSectionAugmentation K (cokernel P.f) W₀ z =
            nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.f) W₀ 0 b := by
  have hcI := nativeD5OriginalCechCochainsOnMorphism_closed K P.f W₀ 1 c hc
  obtain ⟨b, hb⟩ := (injectiveExact _).mp hcI
  exact ⟨b, hb, nativeD5OriginalCechPrimitiveVerticalGlue K W₀ P.f (cokernel.π P.f)
    (cokernel.condition P.f) c b hb⟩

#print axioms nativeD5OriginalOldSameUEnd_primitiveAndQuotient_of_injectiveExact
end HigherReconstruction.D5ActualAffine
end
