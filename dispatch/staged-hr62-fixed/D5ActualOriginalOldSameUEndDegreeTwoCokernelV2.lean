import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! On the original ordered cover, the first primitive of a degree-two
End cocycle projects to a degree-one cocycle for the literal first
cokernel. The primitive is an input; there is no RΓ comparison here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_closed
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c) :
    nativeD5OriginalCechSectionDifferential K (cokernel P.1.f) V 1
      (nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 b) = 0 := by
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 2
        (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) :=
      (nativeD5OriginalCechCochainsOnMorphism_differential K (cokernel.π P.1.f) V 1 b).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 2
        (nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c) :=
      congrArg (fun x : NativeD5OriginalCechSectionSlots K P.1.J V 2 =>
        nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 2 x) hb
    _ = nativeD5OriginalCechCochainsOnMorphism K (P.1.f ≫ (cokernel.π P.1.f)) V 2 c :=
      (nativeD5OriginalCechCochainsOnMorphism_comp K V P.1.f (cokernel.π P.1.f) 2 c).symm
    _ = 0 := (congrArg (fun f : (nativeActualMeetEndModuleSheaf
          ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) ⟶ (cokernel P.1.f) =>
        nativeD5OriginalCechCochainsOnMorphism K f V 2 c) (cokernel.condition P.1.f)).trans
      (nativeD5OriginalCechCochainsOnMorphism_zero K V 2 c)

theorem nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_verticalRead
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1) :
    nativeD5OriginalCechCochainsOnMorphism K P.2.1.f V 1
      (nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 b) =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b :=
  (nativeD5OriginalCechCochainsOnMorphism_comp K V (cokernel.π P.1.f) P.2.1.f 1 b).symm

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_closed
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_verticalRead
end HigherReconstruction.D5ActualAffine
end
