import HigherReconstruction.D5GeoDualSections

/-! Reflexivity belongs to the very source of the specified original
augmentation. It is transported from the actual range using the
same injection; no new reflexive algebra is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {R E Γ : Type u} [CommRing R] [Ring E] [Algebra R E] [Ring Γ] [Algebra R Γ]

theorem originalSource_reflexive_of_exact_augmentation
    {N : ℕ → Type u} [∀ n : ℕ, AddCommGroup (N n)] [∀ n : ℕ, Module R (N n)]
    {d₀ : E →ₗ[R] N 0} {d : ∀ n : ℕ, N n →ₗ[R] N (n+1)}
    (i : Γ →ₐ[R] E) [Module.Finite R (↥i.range)] (hi : Function.Injective i)
    (ac : Augmented (M := N) i.toLinearMap d₀ d)
    {F : Trace.Frame R E} {H : ∀ n, Trace.Frame R (N n)} {Ext : ℕ → Type*}
    (duality : Nonempty (Trace.ProperDuality F H (↥i.range) Ext d₀ d)) :
    Module.IsReflexive R Γ := by
  obtain ⟨du⟩ := duality
  letI : Module.IsReflexive R (↥i.range) := reflexive ac du
  let e := AlgEquiv.ofInjective i hi
  apply Module.IsReflexive.of_split e.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.toLinearMap
  apply LinearMap.ext
  intro x
  exact e.symm_apply_apply x

#print axioms originalSource_reflexive_of_exact_augmentation
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
