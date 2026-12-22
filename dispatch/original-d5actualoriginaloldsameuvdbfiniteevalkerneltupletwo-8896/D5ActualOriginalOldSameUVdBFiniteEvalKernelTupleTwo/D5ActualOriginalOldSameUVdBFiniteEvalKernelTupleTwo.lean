import D5ActualOriginalCechCoefficientStacksOrderedDifferential
import D5ActualFunctionalFiniteEvaluationMorphism
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! Read a degree-two primitive in the actual increasing tuple
complex of the true evaluation kernel back to the same native
ordered degree-two primitive. No derived cohomology or zero
of that tuple cohomology is presumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U
variable (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
local notation "Q₀" => kernel (nativeActualFunctionalFiniteEvaluation p)

theorem nativeD5OriginalOldSameUVdBFiniteEval_kernelTwo_of_tuplePrimitive
    (tupleTwo : ∀ z : NativeD5OriginalCechCoefficientOrderedSlots K Q₀ 2,
      nativeD5OriginalCechCoefficientOrderedDifferential K Q₀ 2 z = 0 →
        ∃ b : NativeD5OriginalCechCoefficientOrderedSlots K Q₀ 1,
          nativeD5OriginalCechCoefficientOrderedDifferential K Q₀ 1 b = z)
    (z : NativeD5OriginalCechSectionSlots K Q₀ ⊤ 2)
    (hz : nativeD5OriginalCechSectionDifferential K Q₀ ⊤ 2 z = 0) :
    ∃ b : NativeD5OriginalCechSectionSlots K Q₀ ⊤ 1,
      nativeD5OriginalCechSectionDifferential K Q₀ ⊤ 1 b = z := by
  let e₁ := nativeD5OriginalCechCoefficientOrderedAddEquiv K Q₀ 1
  let e₂ := nativeD5OriginalCechCoefficientOrderedAddEquiv K Q₀ 2
  let e₃ := nativeD5OriginalCechCoefficientOrderedAddEquiv K Q₀ 3
  have hc : nativeD5OriginalCechCoefficientOrderedDifferential K Q₀ 2 (e₂ z) = 0 := by
    calc
      _ = e₃ (nativeD5OriginalCechSectionDifferential K Q₀ ⊤ 2 z) :=
        (nativeD5OriginalCechCoefficientOrderedDifferential_compare K Q₀ 2 z).symm
      _ = e₃ 0 := congrArg e₃ hz
      _ = 0 := map_zero e₃
  obtain ⟨b, hb⟩ := tupleTwo (e₂ z) hc
  refine ⟨e₁.symm b, e₂.injective ?_⟩
  calc
    _ = nativeD5OriginalCechCoefficientOrderedDifferential K Q₀ 1 (e₁ (e₁.symm b)) :=
      nativeD5OriginalCechCoefficientOrderedDifferential_compare K Q₀ 1 (e₁.symm b)
    _ = nativeD5OriginalCechCoefficientOrderedDifferential K Q₀ 1 b :=
      congrArg (nativeD5OriginalCechCoefficientOrderedDifferential K Q₀ 1) (e₁.apply_symm_apply b)
    _ = _ := hb

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_kernelTwo_of_tuplePrimitive
end HigherReconstruction.D5ActualAffine
end
