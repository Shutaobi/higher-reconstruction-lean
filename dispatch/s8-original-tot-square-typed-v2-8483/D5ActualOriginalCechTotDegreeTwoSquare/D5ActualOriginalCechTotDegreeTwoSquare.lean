import D5ActualOriginalCechTotDegreeTwoClosedCoordinates
import D5ActualOriginalCechTotDegreeTwoCoordinateSquare

/-! The actual signed total differential squares to zero from degree
one to three on the original six opens. No row/global exactness or
derived comparison is used. -/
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

theorem nativeD5OriginalCechTotDifferentialTwo_compOne_apply
    (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotDifferentialOne K P V w) = 0 := by
  let y : NativeD5OriginalCechTotDegreeTwo K P V :=
    (nativeD5OriginalCechSectionDifferential K P.1.J V 1 w.1,
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 w.2 -
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 w.1,
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 w.2)
  have hy : nativeD5OriginalCechTotDifferentialOne K P V w = y :=
    nativeD5OriginalCechTotDifferentialOne_apply K P V w
  have h₀ : nativeD5OriginalCechSectionDifferential K P.1.J V 2 y.1 = 0 :=
    nativeD5OriginalCechSectionDifferential_square_apply K V P.1.J 1 w.1
  have h₁ : nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 y.2.1 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 y.1 = 0 :=
    nativeD5OriginalCechTotSquare_mixedLeft K V P w.1 w.2
  have h₂ : nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 y.2.2 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 y.2.1 = 0 :=
    nativeD5OriginalCechTotSquare_mixedRight K V P w.1 w.2
  have h₃ : nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0 y.2.2 = 0 :=
    nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero K V
      (P.secondCokernelTail next).d₀ (P.secondCokernelTail next).d₁
      (P.secondCokernelTail next).d₀_comp_d₁_zero 0 w.2
  have hy₀ : nativeD5OriginalCechTotDifferentialTwo K P next V y = 0 :=
    nativeD5OriginalCechTotDifferentialTwo_zero_of_coordinates K P next V y h₀ h₁ h₂ h₃
  exact (congrArg (fun z : NativeD5OriginalCechTotDegreeTwo K P V =>
    nativeD5OriginalCechTotDifferentialTwo K P next V z) hy).trans hy₀

theorem nativeD5OriginalCechTotDifferentialTwo_compOne :
    (nativeD5OriginalCechTotDifferentialTwo K P next V).comp
      (nativeD5OriginalCechTotDifferentialOne K P V) = 0 := by
  apply AddMonoidHom.ext
  intro w
  exact nativeD5OriginalCechTotDifferentialTwo_compOne_apply K P next V w

#print axioms nativeD5OriginalCechTotDifferentialTwo_compOne_apply
#print axioms nativeD5OriginalCechTotDifferentialTwo_compOne
end HigherReconstruction.D5ActualAffine
end
