import HigherReconstruction.OddRoofPolyGrade
/-! From polynomiality on every weight quotient to polynomiality on
each ordinary power-series jet, with an exact endpoint at time one. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


def threshold (W n : ℕ) : ℤ := ((W : ℤ)-1)*(n : ℤ)+1

variable {W n : ℕ}

theorem below (hW : 1 < W) {d : ℤ} (hd : d ≤ (n : ℤ)) :
    ((W : ℤ)-1)*d < threshold W n := by
  unfold threshold
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ (W : ℤ)-1 by omega)
  omega

variable [Fintype I] [DecidableEq I] {p : Poly k I}

theorem Tail.H_mem (hW : 1 < W) (hp : Tail W (threshold W n) p) :
    H p ∈ coordIdeal k I ^ n := by
  apply order_coordIdeal
  apply MvPowerSeries.nat_le_order
  intro e hd
  by_contra he
  have hw := hp.scalar he
  have := below hW (show (e.degree : ℤ) ≤ (n : ℤ) by omega)
  omega

theorem Tail.A_mem (hW : 1 < W) (hp : Tail W (threshold W n) p) (j : I) :
    A j p ∈ coordIdeal k I ^ n := by
  apply order_coordIdeal
  apply MvPowerSeries.nat_le_order
  intro e hd
  by_contra he
  exact (below hW (show (e.degree : ℤ)-1 ≤ (n : ℤ) by omega)).not_ge (hp.vector j he)

theorem Tail.B_mem (hW : 1 < W) (hp : Tail W (threshold W n) p) :
    B p ∈ coordIdeal k I ^ n := by
  apply order_coordIdeal
  apply MvPowerSeries.nat_le_order
  intro e hd
  by_contra he
  exact (below hW (show (e.degree : ℤ) ≤ (n : ℤ) by omega)).not_ge (hp.euler he)

structure Time (W : ℕ) (d : ℤ) (p : ℕ → Poly k I) : Prop where
  degree : ∀ t, Grade d (p t)
  positive : ∀ t, Tail W 1 (p t)
  finite : ∀ c : ℤ, ∃ N : ℕ, ∀ t, N < t → Tail W c (p t)

/-- Evaluation at time one via each finite weight quotient. -/
def AtOne (W : ℕ) (p : ℕ → Poly k I) (F : Poly k I) : Prop :=
  ∀ c : ℤ, ∃ N : ℕ, ∀ t, N ≤ t → Tail W c (valueAtOne p t - F)

variable {f g : ℕ → Poly k I} {F : Poly k I}

theorem eval_cut (hW : 1 < W) (t : ℕ)
    (hp : Tail W (threshold W n) (valueAtOne f t - F)) :
    valueAtOne (fun i => Adic.cut (k:=k) (coordIdeal k I) n (H (f i))) t =
      Adic.cut (k:=k) (coordIdeal k I) n (H F) := by
  have hu := hp.H_mem hW
  rw [map_sub, valueAtOne, map_sum] at hu
  rw [valueAtOne, ← map_sum]
  exact Ideal.Quotient.eq.mpr hu

theorem at_jet (hW : 1 < W) (hf : Time W 1 f) (hF : AtOne W f F) (n : ℕ) :
    ∃ N : ℕ, (∀ t, N < t → H (f t) ∈ coordIdeal k I ^ n) ∧
    valueAtOne (fun i => Adic.cut (k:=k) (coordIdeal k I) n (H (f i))) N =
      Adic.cut (k:=k) (coordIdeal k I) n (H F) := by
  obtain ⟨m,hm⟩ := hf.finite (threshold W n)
  obtain ⟨l,hl⟩ := hF (threshold W n)
  exact ⟨max m l,fun t ht => (hm t (lt_of_le_of_lt (le_max_left _ _) ht)).H_mem hW,
    eval_cut hW _ (hl _ (le_max_right _ _))⟩

theorem tangent_jet (hW : 1 < W) (hg : Time W 0 g) (n : ℕ) :
    ∃ N : ℕ, ∀ t, N < t →
      (∀ j, A j (g t) ∈ coordIdeal k I ^ n) ∧ B (g t) ∈ coordIdeal k I ^ n := by
  obtain ⟨m,hm⟩ := hg.finite (threshold W n)
  exact ⟨m,fun t ht => ⟨(hm t ht).A_mem hW,(hm t ht).B_mem hW⟩⟩

#print axioms below
#print axioms Tail.H_mem
#print axioms Tail.A_mem
#print axioms Tail.B_mem
#print axioms eval_cut
#print axioms at_jet
#print axioms tangent_jet
end HigherReconstruction.OddRoof.DiscChart.Weight
