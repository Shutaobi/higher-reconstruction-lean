import D5ActualOriginalChosenMeetRetractsStacksInput
import D5ActualOriginalCechCoefficientStacksOrderedDifferential

/-! Read the degree-one Čech primitive for the same chosen bundle after
the literal old-to-six isomorphism. In the named geometric application
the premise is supplied by VdB 3.2.6 + Stacks 01XC, 01XD, 01FM;
it concerns T₀ itself, not End(T₀) or the evaluation kernel. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUTopSourceOne_of_tuplePrimitive
    (tupleOne : ∀ z : NativeD5OriginalCechCoefficientOrderedSlots K T₀ 1,
      nativeD5OriginalCechCoefficientOrderedDifferential K T₀ 1 z = 0 →
        ∃ b : NativeD5OriginalCechCoefficientOrderedSlots K T₀ 0,
          nativeD5OriginalCechCoefficientOrderedDifferential K T₀ 0 b = z)
    (z : NativeD5OriginalCechSectionSlots K T₀ ⊤ 1)
    (hz : nativeD5OriginalCechSectionDifferential K T₀ ⊤ 1 z = 0) :
    ∃ b : NativeD5OriginalCechSectionSlots K T₀ ⊤ 0,
      nativeD5OriginalCechSectionDifferential K T₀ ⊤ 0 b = z := by
  let e₀ := nativeD5OriginalCechCoefficientOrderedAddEquiv K T₀ 0
  let e₁ := nativeD5OriginalCechCoefficientOrderedAddEquiv K T₀ 1
  let e₂ := nativeD5OriginalCechCoefficientOrderedAddEquiv K T₀ 2
  have hc : nativeD5OriginalCechCoefficientOrderedDifferential K T₀ 1 (e₁ z) = 0 := by
    calc
      _ = e₂ (nativeD5OriginalCechSectionDifferential K T₀ ⊤ 1 z) :=
        (nativeD5OriginalCechCoefficientOrderedDifferential_compare K T₀ 1 z).symm
      _ = e₂ 0 := congrArg e₂ hz
      _ = 0 := map_zero e₂
  obtain ⟨b, hb⟩ := tupleOne (e₁ z) hc
  refine ⟨e₀.symm b, e₁.injective ?_⟩
  calc
    _ = nativeD5OriginalCechCoefficientOrderedDifferential K T₀ 0 (e₀ (e₀.symm b)) :=
      nativeD5OriginalCechCoefficientOrderedDifferential_compare K T₀ 0 (e₀.symm b)
    _ = nativeD5OriginalCechCoefficientOrderedDifferential K T₀ 0 b :=
      congrArg (nativeD5OriginalCechCoefficientOrderedDifferential K T₀ 0) (e₀.apply_symm_apply b)
    _ = _ := hb

#print axioms nativeD5OriginalOldSameUTopSourceOne_of_tuplePrimitive
end HigherReconstruction.D5ActualAffine
end
