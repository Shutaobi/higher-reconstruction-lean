import HigherReconstruction.OddRoofPolySimplex
/-! A finite multiplication lemma: evaluating the polynomial
convolution at one is multiplication of the evaluated coefficients.
Coordinates are indexed in the order used by the manuscript's ODE. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


theorem finite_square {V : Type*} [AddCommMonoid V] (u : ℕ × ℕ → V) (n : ℕ)
    (h : ∀ x : ℕ × ℕ, n ≤ x.1 ∨ n ≤ x.2 → u x = 0) :
    (∑ i ∈ range n, ∑ j ∈ range n, u (i,j)) =
      ∑ d ∈ range (n+n), ∑ x ∈ antidiagonal d, u x := by
  have hd : Set.PairwiseDisjoint (↑(range (n+n))) (fun i : ℕ => antidiagonal i) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hab ((Finset.mem_antidiagonal.mp hx).symm.trans (Finset.mem_antidiagonal.mp hy))
  rw [← Finset.sum_biUnion hd,← Finset.sum_product]
  apply Finset.sum_subset
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hx
    exact Finset.mem_biUnion.mpr ⟨x.1+x.2,mem_range.mpr
      (Nat.add_lt_add (mem_range.mp h₁) (mem_range.mp h₂)),mem_antidiagonal.mpr rfl⟩
  · intro x _ hx
    apply h
    by_contra! hn
    exact hx (mem_product.mpr ⟨mem_range.mpr hn.1,mem_range.mpr hn.2⟩)

variable [DecidableEq I] {W : ℕ} {d : ℤ} {a : ℕ → Poly k I} {F : Poly k I}

theorem AtOne.graded (ha : Time W d a) (hf : AtOne W a F) : F ∈ Pos k I W d := by
  have h := stream_iff.mpr ha
  obtain ⟨v,hv,hr⟩ := reaches_exists h
  exact (reaches_unique hr ((reaches_iff h).mpr hf)) ▸ hv

theorem common_cut (ha : Time W d a) (hf : AtOne W a F) (c : ℤ) :
    ∃ n : ℕ, (∀ i, n ≤ i → a i ∈ space k I W d c) ∧
      F - ∑ i ∈ range n, a i ∈ space k I W d c := by
  have h := stream_iff.mpr ha
  obtain ⟨m,hm⟩ := h.tends c.toNat
  obtain ⟨l,hl⟩ := (reaches_iff h).mpr hf c.toNat
  have le : c ≤ (c.toNat:ℤ)+1 := by omega
  exact ⟨max m l,fun i hi => space_mono le (hm i ((le_max_left _ _).trans hi)),
    space_mono le (hl _ (le_max_right _ _))⟩

#print axioms finite_square
#print axioms AtOne.graded
#print axioms common_cut
end HigherReconstruction.OddRoof.DiscChart.Weight
