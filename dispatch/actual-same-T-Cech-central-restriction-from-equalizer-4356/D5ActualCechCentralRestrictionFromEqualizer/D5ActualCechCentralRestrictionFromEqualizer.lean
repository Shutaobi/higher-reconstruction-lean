import HigherReconstruction.D5GeoCechLabelledRestriction

/-! Construct the global central restriction from the actual local
End reduction and the target's true zero equalizer. No global
restriction map, arbitrary descended isomorphism, or flatness is
assumed. Its kernel is then obtained from the actual signed cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S Γ P Q L P' Q' Δ : Type u} [CommRing R] [CommRing S]
  [Ring Γ] [Algebra R Γ] [Ring P] [Algebra R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [Ring P'] [Algebra R P'] [Algebra S P'] [AddCommGroup Q'] [Module R Q']
  [Ring Δ] [Algebra S Δ]

private def actualEndRangeMap (inc : Δ →ₐ[S] P') (inj : Function.Injective inc)
    (a : Γ →+* P') (h : ∀ x, a x ∈ inc.range) : Γ →+* Δ :=
  (AlgEquiv.ofInjective inc inj).symm.toRingEquiv.toRingHom.comp
    (a.codRestrict inc.range.toSubring h)

private theorem actualEndRangeMap_reads (inc : Δ →ₐ[S] P') (inj : Function.Injective inc)
    (a : Γ →+* P') (h : ∀ x, a x ∈ inc.range) (x : Γ) :
    inc (actualEndRangeMap inc inj a h x) = a x :=
  congrArg Subtype.val ((AlgEquiv.ofInjective inc inj).apply_symm_apply ⟨a x, h x⟩)

theorem actualMarkedSpecialization_fromSameCechEqualizer
    (f : FibreMap R S)
    (i : Γ →ₐ[R] P) (d : P →ₗ[R] Q) (g : Q →ₗ[R] L)
    (r : P →ₐ[R] P') (e₀ : Mod f.t P ≃ₗ[R] P') (e₁ : Mod f.t Q ≃ₗ[R] Q') (d' : P' →ₗ[R] Q')
    (inc : Δ →ₐ[S] P') (hr : ∀ x, e₀ (reduce f.t P x) = r x)
    (hd : ∀ x, e₁ (cut f.t d x) = d' (e₀ x))
    (hi : Function.Injective i) (h₀ : Function.Exact i.toLinearMap d)
    (h₁ : Function.Exact d g) (reg₀ : Regular f.t Q) (reg₁ : Regular f.t L)
    (inj : Function.Injective inc) (image : ∀ y, y ∈ inc.range ↔ d' y = 0)
    (scalar : ∀ a : R, algebraMap R P' a = algebraMap S P' (f.q a)) :
    ∃ p : MarkedSpecialization (Γ := Γ) (Δ := Δ) f, ∀ x, inc (p.red x) = r (i x) := by
  let raw := r.toRingHom.comp i.toRingHom
  have mem (x : Γ) : raw x ∈ inc.range := by
    apply (image _).mpr
    change d' (r (i x)) = 0
    have hz : d (i x) = 0 := (h₀ (i x)).mpr ⟨x, rfl⟩
    rw [← hr, ← hd, cut_apply, hz, map_zero, map_zero]
  let ρ := actualEndRangeMap inc inj raw mem
  have read (x : Γ) : inc (ρ x) = r (i x) := actualEndRangeMap_reads inc inj raw mem x
  have scalarρ (a : R) : ρ (algebraMap R Γ a) = algebraMap S Δ (f.q a) := by
    apply inj
    rw [read, i.commutes, r.commutes, inc.commutes]
    exact scalar a
  have image' (y : P') : (∃ z, inc.toRingHom z = y) ↔ d' y = 0 := image y
  obtain ⟨p, hp⟩ := markedSpecialization_of_cover f i d g r e₀ e₁ d' inc.toRingHom ρ
    hr hd hi h₀ h₁ reg₀ reg₁ inj image' read scalarρ
  exact ⟨p, fun x => (congrArg (fun g : Γ →+* Δ => inc (g x)) hp).trans (read x)⟩

#print axioms actualEndRangeMap_reads
#print axioms actualMarkedSpecialization_fromSameCechEqualizer
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
