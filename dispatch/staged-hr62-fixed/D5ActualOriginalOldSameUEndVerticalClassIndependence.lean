import D5ActualOriginalCechPrimitiveVerticalClassIndependence
import D5ActualNamedOldClosureIndependentCartan

/-! The vertical-column choice-independence for the original old
bundle U, pulled to the literal six charts and then read in its own
actual End sheaf. No choice of U or splitting of an extension is made. -/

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

theorem nativeD5OriginalOldSameUEndPrimitiveVerticalClass_eq_of_boundary
    {I₀ I₁ I₂ : (literalSixChartScheme K).Modules}
    (j : E₀ ⟶ I₀) (m : cokernel j ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (h : (cokernel.π j ≫ m) ≫ d₁ = 0)
    (c : NativeD5OriginalCechSectionSlots K E₀ W₀ 1)
    (a : NativeD5OriginalCechSectionSlots K E₀ W₀ 0)
    (b b' : NativeD5OriginalCechSectionSlots K I₀ W₀ 0)
    (z z' : chartSections W₀ (cokernel j))
    (hb : nativeD5OriginalCechSectionDifferential K I₀ W₀ 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j W₀ 1 c)
    (hb' : nativeD5OriginalCechSectionDifferential K I₀ W₀ 0 b' =
      nativeD5OriginalCechCochainsOnMorphism K j W₀ 1
        (c + nativeD5OriginalCechSectionDifferential K E₀ W₀ 0 a))
    (hz : nativeD5OriginalCechSectionAugmentation K (cokernel j) W₀ z =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) W₀ 0 b)
    (hz' : nativeD5OriginalCechSectionAugmentation K (cokernel j) W₀ z' =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) W₀ 0 b') :
    nativeActualModuleSectionsVerticalClass (op W₀) (cokernel.π j ≫ m) d₁ h
        (nativeActualModuleSectionsCokernelVerticalNegativeCycle (op W₀) j m d₁ h z) =
      nativeActualModuleSectionsVerticalClass (op W₀) (cokernel.π j ≫ m) d₁ h
        (nativeActualModuleSectionsCokernelVerticalNegativeCycle (op W₀) j m d₁ h z') :=
  nativeD5OriginalCechPrimitiveVerticalClass_eq_of_boundary K W₀ j m d₁ h c a b b' z z' hb hb' hz hz'

#print axioms nativeD5OriginalOldSameUEndPrimitiveVerticalClass_eq_of_boundary
end HigherReconstruction.D5ActualAffine
end
