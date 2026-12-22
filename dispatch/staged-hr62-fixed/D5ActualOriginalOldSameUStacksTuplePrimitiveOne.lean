import D5ActualOriginalOldSameUStacksTupleDifferential

/-! Use the actual named increasing-tuple primitive for U itself
to supply the same old signed Čech primitive. Neither vanishing
of End(T₀) nor an unspecified cohomology model is an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalOldSameU_orderedOne_of_oldTuplePrimitive
    (tupleOne : ∀ z : NativeD5OriginalOldSameUStacksTupleSlots K U 1,
      nativeD5OriginalOldSameUStacksTupleDifferential K U 1 z = 0 →
        ∃ b : NativeD5OriginalOldSameUStacksTupleSlots K U 0,
          nativeD5OriginalOldSameUStacksTupleDifferential K U 0 b = z)
    (z : NativeD5OriginalOldSameUOrderedSlots K U 1)
    (hz : nativeD5OriginalOldSameUOrderedDifferential K U 1 z = 0) :
    ∃ b : NativeD5OriginalOldSameUOrderedSlots K U 0,
      nativeD5OriginalOldSameUOrderedDifferential K U 0 b = z := by
  let e₀ := nativeD5OriginalOldSameUStacksTupleAddEquiv K U 0
  let e₁ := nativeD5OriginalOldSameUStacksTupleAddEquiv K U 1
  let e₂ := nativeD5OriginalOldSameUStacksTupleAddEquiv K U 2
  have hc : nativeD5OriginalOldSameUStacksTupleDifferential K U 1 (e₁ z) = 0 := by
    calc
      _ = e₂ (nativeD5OriginalOldSameUOrderedDifferential K U 1 z) :=
        (nativeD5OriginalOldSameUStacksTupleDifferential_compare K U 1 z).symm
      _ = e₂ 0 := congrArg e₂ hz
      _ = 0 := map_zero e₂
  obtain ⟨b,hb⟩ := tupleOne (e₁ z) hc
  refine ⟨e₀.symm b, e₁.injective ?_⟩
  calc
    _ = nativeD5OriginalOldSameUStacksTupleDifferential K U 0 (e₀ (e₀.symm b)) :=
      nativeD5OriginalOldSameUStacksTupleDifferential_compare K U 0 (e₀.symm b)
    _ = nativeD5OriginalOldSameUStacksTupleDifferential K U 0 b :=
      congrArg (nativeD5OriginalOldSameUStacksTupleDifferential K U 0) (e₀.apply_symm_apply b)
    _ = e₁ z := hb

#print axioms nativeD5OriginalOldSameU_orderedOne_of_oldTuplePrimitive
end HigherReconstruction.D5ActualAffine
end
