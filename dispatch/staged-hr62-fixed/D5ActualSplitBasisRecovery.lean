import Mathlib.LinearAlgebra.Basis.Basic

/-! When the actual path columns and a true complementary family form
a basis of the original free ambient presentation, the literal
split recovers the basis of the actual summand. In particular there
is no requirement that the original summand were free globally. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualSplit_columns_basis_of_ambient_basis
    {R M P I J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (i : M →ₗ[R] P) (p : P →ₗ[R] M) (retract : p.comp i = LinearMap.id)
    (b : Module.Basis (I ⊕ J) R P) (v : I → M)
    (actual : ∀ k, b (Sum.inl k) = i (v k))
    (complement : ∀ k, p (b (Sum.inr k)) = 0) :
    ∃ B : Module.Basis I R M, ∀ k, B k = v k := by
  have hpi (x : M) : p (i x) = x := LinearMap.congr_fun retract x
  have basisImage : i ∘ v = (b : I ⊕ J → P) ∘ Sum.inl :=
    funext fun k => (actual k).symm
  have ind : LinearIndependent R v :=
    LinearIndependent.of_comp i
      (basisImage.symm ▸ b.linearIndependent.comp Sum.inl Sum.inl_injective)
  have into : Submodule.span R (Set.range b) ≤ (Submodule.span R (Set.range v)).comap p := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change p (b k) ∈ Submodule.span R (Set.range v)
    cases k with
    | inl k =>
      rw [actual, hpi]
      exact Submodule.subset_span (Set.mem_range_self k)
    | inr k =>
      rw [complement]
      exact Submodule.zero_mem _
  have full : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    have hx := into (b.mem_span (i x))
    change p (i x) ∈ Submodule.span R (Set.range v) at hx
    simpa only [hpi] using hx
  exact ⟨Module.Basis.mk ind full, Module.Basis.mk_apply ind full⟩

#print axioms actualSplit_columns_basis_of_ambient_basis
end HigherReconstruction.D5ActualAffine
end
