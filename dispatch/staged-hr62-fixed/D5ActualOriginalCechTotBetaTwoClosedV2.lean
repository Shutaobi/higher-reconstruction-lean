import D5ActualOriginalCechTotDegreeTwoClosedCoordinates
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
  let b : NativeD5OriginalCechSectionSlots K P.1.J V 2 :=
    nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c
  let y : NativeD5OriginalCechTotDegreeTwo K P V := (b,0,0)
  have hy : nativeD5OriginalCechTotBetaTwo K P V c = y := rfl
  have h₀ : nativeD5OriginalCechSectionDifferential K P.1.J V 2 y.1 = 0 :=
    nativeD5OriginalCechCochainsOnMorphism_closed K P.1.f V 2 c hc
  have hV : nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 b = 0 :=
    nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero K V P.1.f P.d₀ P.comp_d₀_zero 2 c
  have h₁ : nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 y.2.1 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 y.1 = 0 :=
    (congrArg₂ (fun x z : NativeD5OriginalCechSectionSlots K P.2.1.J V 2 => x + z)
      (map_zero (nativeD5OriginalCechSectionDifferential K P.2.1.J V 1)) hV).trans (add_zero 0)
  have h₂ : nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 y.2.2 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 y.2.1 = 0 :=
    (congrArg₂ (fun x z : NativeD5OriginalCechSectionSlots K P.2.2.J V 1 => x - z)
      (map_zero (nativeD5OriginalCechSectionDifferential K P.2.2.J V 0))
      (map_zero (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1))).trans (sub_self 0)
  have h₃ : nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0 y.2.2 = 0 :=
    map_zero (nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0)
  have hzero : nativeD5OriginalCechTotDifferentialTwo K P next V y = 0 :=
    nativeD5OriginalCechTotDifferentialTwo_zero_of_coordinates K P next V y h₀ h₁ h₂ h₃
  exact (congrArg (fun x : NativeD5OriginalCechTotDegreeTwo K P V =>
    nativeD5OriginalCechTotDifferentialTwo K P next V x) hy).trans hzero

#print axioms nativeD5OriginalCechTotBetaTwo_closed
end HigherReconstruction.D5ActualAffine
end
