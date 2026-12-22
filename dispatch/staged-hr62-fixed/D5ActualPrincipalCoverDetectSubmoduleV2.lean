import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Ideal.Maximal

/-! Clearing the denominators of actual localized submodule membership
gives an integral membership test over a principal cover. These
arguments do not need a global finite free presentation. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actual_mem_submodule_after_clearing
    {R D M N : Type*} [CommRing R] [CommRing D] [Algebra R D]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module D N] [IsScalarTower R D N]
    (p : Submonoid R) [IsLocalization p D] (f : M →ₗ[R] N) [IsLocalizedModule p f]
    (L : Submodule R M) (x : M) (h : f x ∈ L.localized' D p f) :
    ∃ s : p, s • x ∈ L := by
  obtain ⟨y, hy, s, hs⟩ := (Submodule.mem_localized' D p f L (f x)).mp h
  have hq : IsLocalizedModule.mk' f y s = IsLocalizedModule.mk' f x (1 : p) :=
    hs.trans (IsLocalizedModule.mk'_one p f x).symm
  obtain ⟨t, ht⟩ := (IsLocalizedModule.mk'_eq_mk'_iff f y x s (1 : p)).mp hq
  refine ⟨t * s, ?_⟩
  have hy' : t • ((1 : p) • y) ∈ L := by
    simpa only [one_smul] using L.smul_mem (t : R) hy
  rw [mul_smul, ht]
  exact hy'

theorem actual_mem_submodule_of_cover_powers
    {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : I → R) (cover : Ideal.span (Set.range a) = ⊤) (L : Submodule R M) (x : M)
    (h : ∀ i, ∃ s : Submonoid.powers (a i), s • x ∈ L) : x ∈ L := by
  let d : Ideal R :=
    { carrier := {r : R | r • x ∈ L}
      zero_mem' := by
        change (0 : R) • x ∈ L
        simpa only [zero_smul] using L.zero_mem
      add_mem' := by
        intro r t hr ht
        change (r + t) • x ∈ L
        rw [add_smul]
        exact L.add_mem hr ht
      smul_mem' := by
        intro r t ht
        change (r * t) • x ∈ L
        rw [mul_smul]
        exact L.smul_mem r ht }
  have htop : d = ⊤ := by
    by_contra hn
    obtain ⟨r, ⟨i, rfl⟩, noPower⟩ :=
      Ideal.exists_disjoint_powers_of_span_eq_top (Set.range a) cover d hn
    obtain ⟨s, hs⟩ := h i
    exact (Set.disjoint_left.mp noPower hs s.property)
  have oneIn : (1 : R) ∈ d := by
    rw [htop]
    exact Submodule.mem_top
  change (1 : R) • x ∈ L at oneIn
  simpa only [one_smul] using oneIn

#print axioms actual_mem_submodule_after_clearing
#print axioms actual_mem_submodule_of_cover_powers
end HigherReconstruction.D5ActualAffine
end
