import D5ActualOriginalCechCoefficientStacksOrderedDifferential

/-! The precise degree-two primitive transport for an actual module
sheaf on the fixed literal six-cover. Separate typechecking of this
signed transport from the possibly large chosen evaluation kernel. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] (E : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechCoefficientOrdered_degreeTwo_of_tuplePrimitive
    (tupleTwo : ∀ z : NativeD5OriginalCechCoefficientOrderedSlots K E 2,
      nativeD5OriginalCechCoefficientOrderedDifferential K E 2 z = 0 →
        ∃ b : NativeD5OriginalCechCoefficientOrderedSlots K E 1,
          nativeD5OriginalCechCoefficientOrderedDifferential K E 1 b = z)
    (z : NativeD5OriginalCechSectionSlots K E ⊤ 2)
    (hz : nativeD5OriginalCechSectionDifferential K E ⊤ 2 z = 0) :
    ∃ b : NativeD5OriginalCechSectionSlots K E ⊤ 1,
      nativeD5OriginalCechSectionDifferential K E ⊤ 1 b = z := by
  let e₁ := nativeD5OriginalCechCoefficientOrderedAddEquiv K E 1
  let e₂ := nativeD5OriginalCechCoefficientOrderedAddEquiv K E 2
  let e₃ := nativeD5OriginalCechCoefficientOrderedAddEquiv K E 3
  have hc : nativeD5OriginalCechCoefficientOrderedDifferential K E 2 (e₂ z) = 0 := by
    calc
      _ = e₃ (nativeD5OriginalCechSectionDifferential K E ⊤ 2 z) :=
        (nativeD5OriginalCechCoefficientOrderedDifferential_compare K E 2 z).symm
      _ = e₃ 0 := congrArg e₃ hz
      _ = 0 := map_zero e₃
  obtain ⟨b, hb⟩ := tupleTwo (e₂ z) hc
  refine ⟨e₁.symm b, e₂.injective ?_⟩
  calc
    _ = nativeD5OriginalCechCoefficientOrderedDifferential K E 1 (e₁ (e₁.symm b)) :=
      nativeD5OriginalCechCoefficientOrderedDifferential_compare K E 1 (e₁.symm b)
    _ = nativeD5OriginalCechCoefficientOrderedDifferential K E 1 b :=
      congrArg (nativeD5OriginalCechCoefficientOrderedDifferential K E 1) (e₁.apply_symm_apply b)
    _ = _ := hb

#print axioms nativeD5OriginalCechCoefficientOrdered_degreeTwo_of_tuplePrimitive
end HigherReconstruction.D5ActualAffine
end
