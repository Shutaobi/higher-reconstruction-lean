import HigherReconstruction.D5FirstVariation

/-!
# From a full power-series contact operator to its weighted jet

Matches the passage to the weighted quotient at lines 4195–4207 of
Reconstruction_of_Hypersurfaces.tex. Identity on the associated graded
is an explicit hypothesis, not a conclusion about arbitrary substitutions.
Membership of F−(H+cδ) and F'−(H+c'δ) in W≥23 remains a separate check
for the manuscript family. The output is not an unconditional theorem
about arbitrary formal isomorphisms. No exponential is assumed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open MvPowerSeries (C)
variable {K : Type*} [Field K]

/-- A normalized substitution times a unit, defined on the full ring.
No inverse or nilpotence is postulated here. -/
structure Normalized (u : S K) (φ : S K →ₐ[K] S K) : Prop where
  unit : IsUnit u
  higher : ∀ j (f : S K), f ∈ W j → u * φ f - f ∈ W (j+1)

namespace Normalized
variable {u : S K} {φ : S K →ₐ[K] S K} (h : Normalized u φ)
include h

theorem respects {f f' : S K} (he : π f = π f') : π (u * φ f) = π (u * φ f') := by
  have hf := (π_eq _ _).mp he
  have h1 := W_anti (by decide : 23 ≤ 24) (h.higher _ _ hf)
  rw [π_eq, ← mul_sub, ← map_sub]
  simpa only [sub_add_cancel] using Ideal.add_mem _ h1 hf

omit h in
def onJet (u : S K) (φ : S K →ₐ[K] S K) (a : J K) :=
  π (u * φ (Classical.choose (π_surj a)))

theorem onJet_π (f : S K) : onJet u φ (π f) = π (u * φ f) :=
  h.respects (Classical.choose_spec (π_surj (π f)))

omit h in
def operator (h : Normalized u φ) : Module.End K (J K) where
  toFun := onJet u φ
  map_add' := by
    intro a b
    obtain ⟨f,rfl⟩ := π_surj a
    obtain ⟨g,rfl⟩ := π_surj b
    rw [← map_add, h.onJet_π, map_add, mul_add, map_add, h.onJet_π, h.onJet_π]
  map_smul' := by
    intro k a
    obtain ⟨f,rfl⟩ := π_surj a
    rw [RingHom.id_apply, π_smul, h.onJet_π, h.onJet_π, π_smul, map_mul φ]
    have hC : φ (C k) = C k := φ.commutes k
    rw [hC, mul_left_comm]

theorem operator_π (f : S K) : h.operator (π f) = π (u * φ f) := h.onJet_π _

theorem tangent : Tangent h.operator where
  unit := by
    have he : h.operator 1 = π u := by simpa using h.operator_π 1
    rw [he]; exact h.unit.map π
  prod := by
    intro a b
    obtain ⟨f,rfl⟩ := π_surj a
    obtain ⟨g,rfl⟩ := π_surj b
    have he : h.operator 1 = π u := by simpa using h.operator_π 1
    rw [← map_mul π, h.operator_π, he, h.operator_π, h.operator_π, map_mul φ]
    simp only [map_mul]
    ring
  raises := by
    intro n f hf
    exact ⟨_, h.higher n f hf, by rw [map_sub, h.operator_π]⟩

/-- A first-jet criterion for full formal equations F and F'. -/
theorem distinguish [CharZero K] {F F' : S K} {c c' : K}
    (hf : F - (H + C c * δ) ∈ W 23)
    (hf' : F' - (H + C c' * δ) ∈ W 23)
    (he : u * φ F - F' ∈ W 23) :
    c = c' := by
  apply h.tangent.firstVariation
  rw [π_smul, π_smul, ← map_add, ← map_add, ← (π_eq _ _).mpr hf,
      ← (π_eq _ _).mpr hf', h.operator_π]
  exact (π_eq _ _).mpr he

end Normalized
end HigherReconstruction.D5Contact.Formal

