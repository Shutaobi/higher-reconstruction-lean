import D5ActualOriginalCechCokernelDegreeOneClosed
import D5ActualNamedOldClosureIndependentCartan
import D5ActualNamedOldClosureSameChosenModule
import D5ActualMeetEndModuleSheaf

/-! Specialize the ordinary inverse Čech witness to the very same
native old bundle coming from the supplied original U, its actual End
module sheaf, and the original six-chart cover. Local quotient lifts are
explicit inputs; this does not assume or assert derived comparison. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUEnd_cokernelSingletonLifts_closed
    (U : (independentOldRawScheme K).Modules)
    (I : (literalSixChartScheme K).Modules)
    (j : nativeActualMeetEndModuleSheaf
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ⟶ I)
    [Mono j] (z : chartSections ⊤ (cokernel j))
    (b : NativeD5OriginalCechSectionSlots K I ⊤ 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) ⊤ 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) ⊤ z) :
    let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
    let E := nativeActualMeetEndModuleSheaf T
    ∃ c : NativeD5OriginalCechSectionSlots K E ⊤ 1,
      nativeD5OriginalCechCochainsOnMorphism K j ⊤ 1 c =
          nativeD5OriginalCechSectionDifferential K I ⊤ 0 b ∧
        nativeD5OriginalCechSectionDifferential K E ⊤ 1 c = 0 :=
  nativeD5OriginalCechCokernelSingletonLifts_closedDegreeOne K j ⊤ z b hb

#print axioms nativeD5OriginalOldSameUEnd_cokernelSingletonLifts_closed
end HigherReconstruction.D5ActualAffine
end
