import D5GeoActualCartanCentralTjurinaBasis

/-! The five coefficients detect equality in the literal
polynomial Tjurina quotient. This is not a formal truncation result. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem coefficients_of_same_mk {p q : Raw K} (h : mk K p = mk K q) :
    coefficients K p = coefficients K q := by
  have hI : p - q ∈ jacobianIdeal K := (Ideal.Quotient.eq (I := jacobianIdeal K)).mp h
  have hr := coefficients_mem_actualJacobianIdeal K hI
  rw [map_sub] at hr
  exact sub_eq_zero.mp hr

theorem actualTjurina_mk_eq_iff_coefficients (p q : Raw K) :
    mk K p = mk K q ↔ coefficients K p = coefficients K q := by
  refine ⟨coefficients_of_same_mk K, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := normalToQuotient_surjective K (mk K p)
  obtain ⟨b, hb⟩ := normalToQuotient_surjective K (mk K q)
  have ea : a = coefficients K p := by
    simpa only [coefficients_linearNormal] using
      (coefficients_of_same_mk K (p := linearNormal K a) ha)
  have eb : b = coefficients K q := by
    simpa only [coefficients_linearNormal] using
      (coefficients_of_same_mk K (p := linearNormal K b) hb)
  calc
    _ = normalToQuotient K a := ha.symm
    _ = normalToQuotient K b := congrArg (normalToQuotient K) (ea.trans (h.trans eb.symm))
    _ = _ := hb

#print axioms coefficients_of_same_mk
#print axioms actualTjurina_mk_eq_iff_coefficients
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
