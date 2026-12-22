import Mathlib.RingTheory.Filtration

/-! # Dropping one prime costs bounded adic order
When x is nonzero modulo P, Artin-Rees applied to P+(x) gives a
uniform order loss c when cancelling x modulo P. -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth
universe u
variable {R : Type u} [CommRing R] (m : Ideal R) {P Q : Ideal R}

theorem artin (I : Ideal R) [IsNoetherianRing R] :
    ∃ c : ℕ, ∀ n : ℕ, m^(n+c) ⊓ I ≤ m^n * I := by
  obtain ⟨c,h⟩ := Ideal.exists_pow_inf_eq_pow_smul m I
  refine ⟨c,fun n => ?_⟩
  specialize h (n+c) (Nat.le_add_left c n)
  rw [Nat.add_sub_cancel,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.smul_eq_mul] at h
  rw [h]
  exact Ideal.mul_mono le_rfl inf_le_right

theorem cancel_order [IsNoetherianRing R] (hp : P.IsPrime) {x : R} (hx : x ∉ P) :
    ∃ c : ℕ, ∀ (n : ℕ) (y : R), x*y ∈ P ⊔ m^(n+c) → y ∈ P ⊔ m^n := by
  obtain ⟨c,h⟩ := artin m (P ⊔ Ideal.span {x})
  refine ⟨c,fun n y hy => ?_⟩
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hy
  have bx : b ∈ P ⊔ Ideal.span {x} := by
    have t : x*y ∈ P ⊔ Ideal.span {x} :=
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    rw [←e] at t
    exact ((P ⊔ Ideal.span {x}).add_mem_iff_right (Ideal.mem_sup_left ha)).mp t
  have bn := h n (show b ∈ m^(n+c) ⊓ (P ⊔ Ideal.span {x}) from ⟨hb,bx⟩)
  rw [Ideal.mul_sup] at bn
  obtain ⟨d,hd,g,hg,eg⟩ := Submodule.mem_sup.mp bn
  obtain ⟨z,hz,rfl⟩ := Ideal.mem_mul_span_singleton.mp hg
  have t : x*(y-z) ∈ P := by
    rw [mul_sub,←e,←eg,mul_comm x z,←add_assoc,add_sub_cancel_right]
    exact P.add_mem ha (Ideal.mul_le_left hd)
  have j : y-z ∈ P := (hp.mem_or_mem t).resolve_left hx
  exact Submodule.mem_sup.mpr ⟨_,j,z,hz,sub_add_cancel y z⟩

#print axioms cancel_order
end HigherReconstruction.PrimeGrowth
