import D5ActualOriginalCechTotDOneCoordinates
import D5ActualOriginalCechTotDegreeTwoCoordinateSquare

/-! Apply the checked mixed cancellations to the two exact D₁
projections, in their typed original cochain slots. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotDTwo_DOne_mixedLeft (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechSectionDifferential K P.2.1.J V 1
        (nativeD5OriginalCechTotDifferentialOne K P V w).2.1 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2
        (nativeD5OriginalCechTotDifferentialOne K P V w).1 = 0 := by
  let f : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 →
      NativeD5OriginalCechSectionSlots K P.1.J V 2 →
      NativeD5OriginalCechSectionSlots K P.2.1.J V 2 :=
    fun x y => nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 x +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 y
  exact (congrArg₂ f (nativeD5OriginalCechTotDOne_middle K P V w)
    (nativeD5OriginalCechTotDOne_first K P V w)).trans
    (nativeD5OriginalCechTotSquare_mixedLeft K V P w.1 w.2)

theorem nativeD5OriginalCechTotDTwo_DOne_mixedRight (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechSectionDifferential K P.2.2.J V 0
        (nativeD5OriginalCechTotDifferentialOne K P V w).2.2 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1
        (nativeD5OriginalCechTotDifferentialOne K P V w).2.1 = 0 := by
  let f : NativeD5OriginalCechSectionSlots K P.2.2.J V 0 →
      NativeD5OriginalCechSectionSlots K P.2.1.J V 1 →
      NativeD5OriginalCechSectionSlots K P.2.2.J V 1 :=
    fun x y => nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 x -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 y
  exact (congrArg₂ f (nativeD5OriginalCechTotDOne_last K P V w)
    (nativeD5OriginalCechTotDOne_middle K P V w)).trans
    (nativeD5OriginalCechTotSquare_mixedRight K V P w.1 w.2)

#print axioms nativeD5OriginalCechTotDTwo_DOne_mixedLeft
#print axioms nativeD5OriginalCechTotDTwo_DOne_mixedRight
end HigherReconstruction.D5ActualAffine
end
