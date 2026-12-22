import D5ActualOriginalCechCoefficientStacksTuplePrimitiveTwo
import D5ActualFunctionalFiniteEvaluationMorphism
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! Apply the literal signed transport to the true kernel of the
actual same-U evaluation morphism. The exact degree-two tuple
primitive remains the named input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}

theorem nativeD5OriginalOldSameUVdBFiniteEval_kernelTwo_of_tuplePrimitive
    (p : Fin r → (nativeD5OriginalChosenBundleOnLiteralSix K U ⟶
      nativeStructureModule (literalSixChartScheme K))) :
    let Q : (literalSixChartScheme K).Modules := kernel (nativeActualFunctionalFiniteEvaluation p)
    (∀ z : NativeD5OriginalCechCoefficientOrderedSlots K Q 2,
        nativeD5OriginalCechCoefficientOrderedDifferential K Q 2 z = 0 →
          ∃ b : NativeD5OriginalCechCoefficientOrderedSlots K Q 1,
            nativeD5OriginalCechCoefficientOrderedDifferential K Q 1 b = z) →
      ∀ z : NativeD5OriginalCechSectionSlots K Q ⊤ 2,
        nativeD5OriginalCechSectionDifferential K Q ⊤ 2 z = 0 →
          ∃ b : NativeD5OriginalCechSectionSlots K Q ⊤ 1,
            nativeD5OriginalCechSectionDifferential K Q ⊤ 1 b = z :=
  nativeD5OriginalCechCoefficientOrdered_degreeTwo_of_tuplePrimitive K
    (kernel (nativeActualFunctionalFiniteEvaluation p))

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_kernelTwo_of_tuplePrimitive
end HigherReconstruction.D5ActualAffine
end
