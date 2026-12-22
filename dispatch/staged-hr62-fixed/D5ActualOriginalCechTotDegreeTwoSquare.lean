import D5ActualOriginalCechTotDegreeThreeTerms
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
  have h₀ := nativeD5OriginalCechSectionDifferential_square_apply K V P.1.J 1 w.1
  have h₁ := nativeD5OriginalCechTotSquare_mixedLeft K V P w.1 w.2
  have h₂ := nativeD5OriginalCechTotSquare_mixedRight K V P w.1 w.2
  have h₃ := nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero K V
    (P.secondCokernelTail next).d₀ (P.secondCokernelTail next).d₁
    (P.secondCokernelTail next).d₀_comp_d₁_zero 0 w.2
  rw [nativeD5OriginalCechTotDifferentialOne_apply, nativeD5OriginalCechTotDifferentialTwo_apply]
  exact Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ h₃))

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
