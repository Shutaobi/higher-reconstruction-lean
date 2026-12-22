import HigherReconstruction.OddRoofPolyPath
/-! The two actual pure scalar MC elements. The signs below are those
of the suspended correction; no coordinate factor is discarded. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I]

def pureU (f : MvPowerSeries I k) : Poly k I :=
  fun s => if s = ∅ then mon 1 f else 0

abbrev source (f : MvPowerSeries I k) : Poly k I := pureU (-f)

@[simp] theorem pure_H (f : MvPowerSeries I k) : H (pureU f) = f := by
  change (pureU f ∅) 1 = _
  rw [pureU, if_pos rfl]
  exact Finsupp.single_eq_same

@[simp] theorem source_H (f : MvPowerSeries I k) : H (source f) = -f := pure_H _

theorem pure_support (f : MvPowerSeries I k) {s : Finset (Option I)} {r : ℤ}
    (h : (pureU f s) r ≠ 0) : s = ∅ ∧ r = 1 := by
  by_cases hs : s = ∅
  · refine ⟨hs,?_⟩
    by_contra hr
    apply h
    rw [hs,pureU,if_pos rfl]
    exact Finsupp.single_eq_of_ne hr
  · rw [pureU,if_neg hs] at h
    exact (h rfl).elim

theorem pure_grade (f : MvPowerSeries I k) : Grade 1 (pureU f) := by
  intro s r h
  obtain ⟨rfl,rfl⟩ := pure_support f h
  simp [deg]


theorem pure_contract (z : Labels I) (f : MvPowerSeries I k) (j : Option I)
    (s : Finset (Option I)) : contract (order z) j (pureU f) s = 0 := by
  simp [contract,pureU]

variable [Fintype I] {W : ℕ} {f : MvPowerSeries I k}

theorem pure_master (z : Labels I) (p : Poly k I) (s : Finset (Option I)) :
    half z p (pureU f) s = 0 := by
  simp [half,wedge,pure_contract]

theorem pure_tail (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3) : Tail W 1 (pureU f) := by
  intro s r e he
  have hn : (pureU f s) r ≠ 0 := fun h => he (by rw [h,map_zero])
  obtain ⟨rfl,rfl⟩ := pure_support f hn
  change coeff e (H (pureU f)) ≠ 0 at he
  rw [pure_H] at he
  have hl : 3 ≤ e.degree := le_of_not_gt fun h => he (Characteristic.Unfold.Smith.cubic hf e h)
  have h1 := mul_le_mul_of_nonneg_left (show (3 : ℤ) ≤ e.degree by omega)
    (show 0 ≤ (W : ℤ)-1 by omega)
  simp [weight,theta,eta]
  omega

theorem pure_point (z : Labels I) (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3) : Point z W (pureU f) :=
  ⟨pure_grade f, pure_tail hW hf, pure_master z _⟩

theorem source_point (z : Labels I) (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3) : Point z W (source f) :=
  pure_point z hW (Submodule.neg_mem _ hf)

#print axioms pure_H
#print axioms source_H
#print axioms pure_support
#print axioms pure_grade
#print axioms pure_contract
#print axioms pure_master
#print axioms pure_tail
#print axioms pure_point
#print axioms source_point
end HigherReconstruction.OddRoof.DiscChart.Weight
