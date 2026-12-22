import HigherReconstruction.HAExact

/-! The actual restriction of the completed augmentation induces a marked
ring identification on degree-zero classes modulo the native parameter.
The match to the central McKay endomorphism chart is a separate input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

universe u
variable {R Γ P Q L P' Q' : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [Ring P'] [Algebra R P'] [AddCommGroup Q'] [Module R Q']
  {i : Γ →ₐ[R] P} {d : P →ₗ[R] Q} {g : Q →ₗ[R] L} {t : R}

/-- The underlying maps are the restrictions on the same completed
Čech row. In particular this result supplies neither the geometric
restrictions nor an isomorphism to an independently chosen McKay list. -/
theorem marked_cut_ring (r : P →ₐ[R] P') (e₀ : Mod t P ≃ₗ[R] P')
    (e₁ : Mod t Q ≃ₗ[R] Q') (d' : P' →ₗ[R] Q')
    (hr : ∀ x, e₀ (reduce t P x) = r x)
    (hd : ∀ x, e₁ (cut t d x) = d' (e₀ x))
    (hi : Function.Injective i)
    (h₀ : Function.Exact i.toLinearMap d) (h₁ : Function.Exact d g)
    (reg₀ : Regular t Q) (reg₁ : Regular t L) :
    ∃ A : Subalgebra R P', ∃ f : Γ →ₐ[R] A,
      (∀ x, x ∈ A ↔ d' x = 0) ∧
      (∀ x, (f x : P') = r (i x)) ∧
      (∀ x, f x = 0 ↔ ∃ y, t • y = x) ∧
      ∃ E : (Γ ⧸ RingHom.ker f.toRingHom) ≃+* A,
        ∀ x, E (Ideal.Quotient.mk _ x) = f x := by
  let F := r.comp i
  have range_iff (x : P') : x ∈ F.range ↔ d' x = 0 := by
    obtain ⟨u,rfl⟩ := e₀.surjective x
    obtain ⟨v,rfl⟩ := onto t P u
    rw [← hd,e₁.map_eq_zero_iff]
    constructor
    · rintro ⟨w,hw⟩
      change r (i w) = e₀ (reduce t P v) at hw
      have he := e₀.injective ((hr (i w)).trans hw)
      exact (exact_cut h₀ h₁ reg₁ _).mpr ⟨reduce t Γ w,he⟩
    · intro h
      obtain ⟨w,hw⟩ := lift_cycle h₀ h₁ reg₁ v h
      exact ⟨w,(hr (i w)).symm.trans (congrArg e₀ hw)⟩
  let f := F.rangeRestrict
  have k (x : Γ) : f x = 0 ↔ ∃ y, t • y = x := by
    rw [← Subtype.coe_inj]
    change r (i x) = 0 ↔ _
    rw [← hr,e₀.map_eq_zero_iff]
    change reduce t P (i.toLinearMap x) = 0 ↔ _
    rw [← cut_apply]
    constructor
    · intro hz
      apply (zero t x).mp
      exact (inject_cut hi h₀ reg₀) (hz.trans (map_zero _).symm)
    · intro h
      rw [(zero t x).mpr h,map_zero]
  exact ⟨F.range,f,range_iff,fun _ => rfl,k,
    RingHom.quotientKerEquivOfSurjective (f:=f.toRingHom) F.rangeRestrict_surjective,
    fun _ => rfl⟩

#print axioms marked_cut_ring
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
