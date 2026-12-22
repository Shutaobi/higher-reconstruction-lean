import D5ActualCentralMcKayD5InvariantOrigin

/-! Cofinality on the same original origin, separated from the
equation proof. The natural exponent equality is transported before
instantiating the elements, never by reducing ideal powers. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
variable {R : Type*} [CommRing R]

private theorem cofinal_sup_pow_of_bounds {A B I : Ideal R}
    (n m k : ℕ) (hk : n + m = k) (ha : A ^ n ≤ I) (hb : B ^ m ≤ I) :
    (A ⊔ B) ^ k ≤ I := by
  have h : (A ⊔ B) ^ (n + m) ≤ A ^ n ⊔ B ^ m :=
    Ideal.sup_pow_add_le_pow_sup_pow (I := A) (J := B)
  exact hk ▸ le_trans h (sup_le ha hb)

theorem axisOrigin_pow_le_invariantOrigin (a b i half : R)
    (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    axisOriginIdeal a b ^ 24 ≤ invariantOriginIdeal a b i half := by
  let I := invariantOriginIdeal a b i half
  have hy : invariantY a b i half ∈ I := Ideal.subset_span (by simp)
  have hz : invariantZ a b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨ha, hb⟩ := invariantOrigin_axes_pow_mem a b i half hi hh I hy hz
  have ha' : Ideal.span ({a} : Set R) ^ 12 ≤ I := by
    rw [Ideal.span_singleton_pow]
    refine Ideal.span_le.mpr ?_
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ ha
  have hb' : Ideal.span ({b} : Set R) ^ 12 ≤ I := by
    rw [Ideal.span_singleton_pow]
    refine Ideal.span_le.mpr ?_
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ hb
  rw [axisOriginIdeal]
  exact cofinal_sup_pow_of_bounds 12 12 24 (by decide) ha' hb'

#print axioms axisOrigin_pow_le_invariantOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
