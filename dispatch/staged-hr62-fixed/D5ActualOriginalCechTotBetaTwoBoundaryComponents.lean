import D5ActualOriginalCechTotDegreeThreeTerms

/-! Literal coordinate readback of a total boundary of the original
degree-two Čech image. These are the signs of the existing D₁, and
no local lifting, acyclicity, or homotopy-class equality is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotBetaTwo_boundary_components
    (w : NativeD5OriginalCechTotDegreeOne K P V)
    (c : NativeD5OriginalCechSectionSlots K E V 2)
    (h : nativeD5OriginalCechTotDifferentialOne K P V w =
      nativeD5OriginalCechTotBetaTwo K P V c) :
    nativeD5OriginalCechSectionDifferential K P.1.J V 1 w.1 =
        nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c ∧
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 w.2 =
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 w.1 ∧
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 w.2 = 0 := by
  let B := NativeD5OriginalCechTotDegreeTwo K P V
  let y : B := (nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c, 0, 0)
  have hy : nativeD5OriginalCechTotBetaTwo K P V c = y := rfl
  have r := ((nativeD5OriginalCechTotDifferentialOne_apply K P V w).symm.trans h).trans hy
  have rm : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 w.2 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 w.1 = 0 :=
    congrArg (fun z : B => z.2.1) r
  exact ⟨congrArg (fun z : B => z.1) r, sub_eq_zero.mp rm,
    congrArg (fun z : B => z.2.2) r⟩

#print axioms nativeD5OriginalCechTotBetaTwo_boundary_components
end HigherReconstruction.D5ActualAffine
end
