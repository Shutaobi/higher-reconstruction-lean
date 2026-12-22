import Mathlib.Algebra.Group.Hom.Basic

/-! Degree-one diagram chase for actual normalization Čech rows.
All arrows here are additive. This lemma is independent of the
proof that actual affine-normalization and node maps supply the
indicated commuting squares and exactness assertions. -/
namespace HigherReconstruction.HROriginalKMCechNormalizationChase
universe u
variable {R₀ R₁ R₂ P₀ P₁ P₂ N₀ N₁ : Type u}
  [AddCommGroup R₀] [AddCommGroup R₁] [AddCommGroup R₂]
  [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup N₀] [AddCommGroup N₁]

theorem closedNormalizationCech_exact
    (dR₀ : R₀ →+ R₁) (dR₁ : R₁ →+ R₂)
    (dP₀ : P₀ →+ P₁) (dP₁ : P₁ →+ P₂) (dN₀ : N₀ →+ N₁)
    (i₀ : R₀ →+ P₀) (i₁ : R₁ →+ P₁) (i₂ : R₂ →+ P₂)
    (q₀ : P₀ →+ N₀) (q₁ : P₁ →+ N₁)
    (hi₀ : ∀ x, dP₀ (i₀ x) = i₁ (dR₀ x))
    (hi₁ : ∀ x, dP₁ (i₁ x) = i₂ (dR₁ x))
    (hq₀ : ∀ x, dN₀ (q₀ x) = q₁ (dP₀ x))
    (hi₁inj : Function.Injective i₁)
    (hqp : ∀ x, q₁ (i₁ x) = 0)
    (hLocal : ∀ x, q₀ x = 0 → ∃ a, i₀ a = x)
    (hComponents : ∀ x, dP₁ x = 0 → ∃ a, dP₀ a = x)
    (hIncidence : ∀ x, dN₀ x = 0 → ∃ a, dP₀ a = 0 ∧ q₀ a = x)
    (z : R₁) (hz : dR₁ z = 0) : ∃ a, dR₀ a = z := by
  have h : dP₁ (i₁ z) = 0 := by rw [hi₁,hz,map_zero]
  obtain ⟨a,ha⟩ := hComponents (i₁ z) h
  have hn : dN₀ (q₀ a) = 0 := by rw [hq₀,ha,hqp]
  obtain ⟨n,hn₁,hn₂⟩ := hIncidence (q₀ a) hn
  have hc : q₀ (a-n) = 0 := by rw [map_sub,hn₂,sub_self]
  obtain ⟨b,hb⟩ := hLocal (a-n) hc
  refine ⟨b,hi₁inj ?_⟩
  rw [←hi₀,hb,map_sub,ha,hn₁,sub_zero]

#print axioms closedNormalizationCech_exact
end HigherReconstruction.HROriginalKMCechNormalizationChase
