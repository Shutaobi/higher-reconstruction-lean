import HigherReconstruction.ContactFormalFinite

/-! Coefficient sums are evaluation at 1 on a finitely-supported path;
the evaluation really commutes with the ODE product convolution. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k U V W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def valueAtOne {W : Type*} [AddCommMonoid W] (a : ℕ → W) (N : ℕ) : W :=
  ∑ i ∈ range (N+1), a i

theorem valueAtOne_extend (a : ℕ → W) (m n : ℕ) (hmn : m ≤ n)
    (ha : ∀ i, m < i → a i = 0) : valueAtOne a m = valueAtOne a n := by
  unfold valueAtOne
  apply Finset.sum_subset
  · exact range_mono (by omega)
  · intro i hi hni
    exact ha i (by simpa only [mem_range, not_lt] using hni)

theorem valueAtOne_product (B : U →ₗ[k] V →ₗ[k] W)
    (a : ℕ → U) (b : ℕ → V) (m n : ℕ)
    (ha : ∀ i, m < i → a i = 0) (hb : ∀ i, n < i → b i = 0) :
    valueAtOne (binConv B a b) (m+n) = B (valueAtOne a m) (valueAtOne b n) := by
  classical
  unfold valueAtOne binConv
  simp only [map_sum, LinearMap.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => B (a p.1) (b p.2))]
  let box := (range (m+1)) ×ˢ (range (n+1))
  let f : ℕ × ℕ → ℕ := fun p => p.1+p.2
  let F : ℕ × ℕ → W := fun p => B (a p.1) (b p.2)
  change ∑ i ∈ range (m+n+1), ∑ p ∈ antidiagonal i, F p = ∑ p ∈ box, F p
  have inside : ∀ p ∈ box, f p ∈ range (m+n+1) := by
    intro p hp
    simp only [box, mem_product, mem_range] at hp
    simp only [mem_range,f]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to inside F]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.sum_subset
  · intro p hp
    exact mem_antidiagonal.mpr (mem_filter.mp hp).2
  · intro p hp hout
    have hx : p ∉ box := fun pp => hout (mem_filter.mpr ⟨pp,mem_antidiagonal.mp hp⟩)
    have hz : m < p.1 ∨ n < p.2 := by
      simpa only [box, mem_product, mem_range, not_and_or, not_lt, Nat.succ_le_iff] using hx
    rcases hz with h | h
    · simp [F, ha _ h]
    · simp [F, hb _ h]

#print axioms valueAtOne_product
end HigherReconstruction.ContactFormal
