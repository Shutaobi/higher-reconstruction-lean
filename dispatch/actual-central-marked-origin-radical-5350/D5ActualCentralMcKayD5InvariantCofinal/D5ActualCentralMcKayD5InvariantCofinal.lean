import D5ActualCentralMcKayD5InvariantOrigin

/-! The exact original origin and the upstairs two-axis origin have
the same radical. For the finitely generated ideals in the actual
polynomial or formal pair ring this is the completion-cofinality
criterion, without comparing/reducing high ideal powers in Lean. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
variable {R : Type*} [CommRing R]

theorem axisOrigin_le_invariantOrigin_radical (a b i half : R)
    (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    axisOriginIdeal a b ≤ (invariantOriginIdeal a b i half).radical := by
  let I := invariantOriginIdeal a b i half
  have hy : invariantY a b i half ∈ I := Ideal.subset_span (by simp)
  have hz : invariantZ a b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨ha, hb⟩ := invariantOrigin_axes_pow_mem a b i half hi hh I hy hz
  have ar : a ∈ I.radical := Ideal.mem_radical_iff.mpr ⟨12, ha⟩
  have br : b ∈ I.radical := Ideal.mem_radical_iff.mpr ⟨12, hb⟩
  rw [axisOriginIdeal]
  apply sup_le
  · refine Ideal.span_le.mpr ?_
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ ar
  · refine Ideal.span_le.mpr ?_
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ br

theorem invariantOrigin_radical_eq_axisOrigin (a b i half : R)
    (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    (invariantOriginIdeal a b i half).radical = (axisOriginIdeal a b).radical :=
  le_antisymm (Ideal.radical_mono (invariantOrigin_le_axisOrigin a b i half))
    (((Ideal.radical_isRadical (invariantOriginIdeal a b i half)).radical_le_iff).mpr
      (axisOrigin_le_invariantOrigin_radical a b i half hi hh))

#print axioms axisOrigin_le_invariantOrigin_radical
#print axioms invariantOrigin_radical_eq_axisOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
