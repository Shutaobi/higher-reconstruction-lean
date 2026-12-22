import D5ActualSpanningFamilyReferenceBasis

/-! The given unit column, not an arbitrary nonzero multiple, survives
finite path selection. If the remaining offered columns lie in the
kernel of the original projection, that same projection is the
distinguished coordinate of the resulting basis. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualSpanningFamily_select_retaining_mark
    {K M I J : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype I]
    (ref : Module.Basis I K M) (v : J → M) (root : J) (p₀ : M →ₗ[K] K)
    (one : p₀ (v root) = 1) (others : ∀ j ≠ root, p₀ (v j) = 0)
    (gen : Submodule.span K (Set.range v) = ⊤) :
    ∃ (s : I → J) (b : Module.Basis I K M) (i₀ : I),
      Function.Injective s ∧ s i₀ = root ∧
      (∀ i, b i = v (s i)) ∧
      p₀ (b i₀) = 1 ∧ ∀ i ≠ i₀, p₀ (b i) = 0 := by
  classical
  letI : Module.Finite K M := Module.Finite.of_basis ref
  have vroot : v root ≠ 0 := by
    intro h
    have q := one
    rw [h, map_zero] at q
    exact zero_ne_one q
  have seedIndependent : LinearIndepOn K v ({root} : Set J) :=
    linearIndepOn_singleton_iff.mpr vroot
  obtain ⟨S, _, rootIn, spans, independent⟩ :=
    exists_linearIndepOn_extension seedIndependent (Set.subset_univ ({root} : Set J))
  let w (a : S) := v a.val
  have hw : LinearIndependent K w := independent
  have rng : Set.range w = v '' S := by
    ext m
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have full : Submodule.span K (Set.range w) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Submodule.span_le.mpr
    rintro m ⟨a, rfl⟩
    rw [rng]
    exact spans ⟨a, Set.mem_univ _, rfl⟩
  letI : Finite S := hw.finite
  letI : Fintype S := Fintype.ofFinite S
  let raw := Module.Basis.mk hw (top_le_iff.mpr full)
  have card : Fintype.card S = Fintype.card I :=
    (Module.finrank_eq_card_basis raw).symm.trans (Module.finrank_eq_card_basis ref)
  let e : S ≃ I := Fintype.equivOfCardEq card
  let j₀ : S := ⟨root, rootIn (Set.mem_singleton root)⟩
  let s : I → J := Subtype.val ∘ e.symm
  let b := raw.reindex e
  have s0 : s (e j₀) = root := congrArg Subtype.val (e.symm_apply_apply j₀)
  have inj : Function.Injective s := Subtype.val_injective.comp e.symm.injective
  have br (i : I) : b i = v (s i) := by
    change raw.reindex e i = _
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.mk_apply _ _ _
  refine ⟨s, b, e j₀, inj, s0, br, ?_, ?_⟩
  · rw [br, s0]
    exact one
  · intro i h
    rw [br]
    apply others
    intro same
    exact h (inj (same.trans s0.symm))

#print axioms actualSpanningFamily_select_retaining_mark
end HigherReconstruction.D5ActualAffine
end
