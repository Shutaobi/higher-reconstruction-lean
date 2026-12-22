import D5ActualOriginalCechTotDOneCoordinates
import D5ActualOriginalCechTotDegreeTwoCoordinateSquare

/-! The outer coordinates of D₂ on the actual D₁ image, on the same
original cover and the literal third column map. -/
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

theorem nativeD5OriginalCechTotDTwo_DOne_first (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechSectionDifferential K P.1.J V 2
      (nativeD5OriginalCechTotDifferentialOne K P V w).1 = 0 := by
  let f : NativeD5OriginalCechSectionSlots K P.1.J V 2 →
      NativeD5OriginalCechSectionSlots K P.1.J V 3 :=
    fun z => nativeD5OriginalCechSectionDifferential K P.1.J V 2 z
  exact (congrArg f (nativeD5OriginalCechTotDOne_first K P V w)).trans
    (nativeD5OriginalCechSectionDifferential_square_apply K V P.1.J 1 w.1)

theorem nativeD5OriginalCechTotDTwo_DOne_last (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0
      (nativeD5OriginalCechTotDifferentialOne K P V w).2.2 = 0 := by
  let Q := P.secondCokernelTail next
  have h : P.d₁ ≫ Q.d₁ = 0 :=
    (congrArg (fun f : P.2.1.J ⟶ P.2.2.J => f ≫ Q.d₁)
      (P.secondCokernelTail_differentials next).1).symm.trans Q.d₀_comp_d₁_zero
  let F : NativeD5OriginalCechSectionSlots K P.2.2.J V 0 →
      NativeD5OriginalCechSectionSlots K next.J V 0 :=
    fun z => nativeD5OriginalCechCochainsOnMorphism K Q.d₁ V 0 z
  exact (congrArg F (nativeD5OriginalCechTotDOne_last K P V w)).trans
    (nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero K V P.d₁ Q.d₁ h 0 w.2)

#print axioms nativeD5OriginalCechTotDTwo_DOne_first
#print axioms nativeD5OriginalCechTotDTwo_DOne_last
end HigherReconstruction.D5ActualAffine
end
