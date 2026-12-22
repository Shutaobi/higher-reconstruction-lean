import D5ActualOriginalCechTotDegreeThreeTerms
import D5ActualOriginalCechTotDegreeTwoCoordinateSquare

/-! An actual signed degree-two cocycle on the original finite affine
cover maps to a closed total cochain via the first injective arrow.
This does not assert that every closed total cochain is so obtained. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotBetaTwo_closed
    (c : NativeD5OriginalCechSectionSlots K E V 2)
    (hc : nativeD5OriginalCechSectionDifferential K E V 2 c = 0) :
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotBetaTwo K P V c) = 0 := by
  let b := nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c
  have hH : nativeD5OriginalCechSectionDifferential K P.1.J V 2 b = 0 :=
    nativeD5OriginalCechCochainsOnMorphism_closed K P.1.f V 2 c hc
  have hV : nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 b = 0 :=
    nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero K V P.1.f P.d₀ P.comp_d₀_zero 2 c
  have hB : nativeD5OriginalCechTotBetaTwo K P V c = (b,0,0) := rfl
  rw [hB, nativeD5OriginalCechTotDifferentialTwo_apply]
  refine Prod.ext hH (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 0 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 b = 0
    rw [map_zero, hV, add_zero]
  · change nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 0 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 0 = 0
    rw [map_zero, map_zero, sub_self]
  · exact map_zero (nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0)

#print axioms nativeD5OriginalCechTotBetaTwo_closed
end HigherReconstruction.D5ActualAffine
end
