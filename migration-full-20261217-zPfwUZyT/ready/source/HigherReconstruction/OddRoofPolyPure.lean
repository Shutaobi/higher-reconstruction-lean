import HigherReconstruction.OddRoofPolySource
import HigherReconstruction.OddRoofPolyFrame
/-! Exact signed scalar input to the angular comparison. These are
coefficients of the polyvector, not values of arbitrary higher Taylor
operations on arbitrary normalized words. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I]

theorem source_at (f : MvPowerSeries I k) (e : I →₀ ℕ) :
    entry ⟨∅,1,e⟩ (source f) = -coeff e f := by
  change coeff e (H (source f)) = _
  rw [source_H,map_neg]

theorem source_coeff (f : MvPowerSeries I k) (j : Key I) :
    entry j (source f) = if j.s = ∅ ∧ j.r = 1 then -coeff j.e f else 0 := by
  split
  · rename_i h
    rw [entry_apply,h.1,h.2]
    exact source_at f j.e
  rename_i h
  by_contra u
  exact h (pure_support (-f) (s:=j.s) (r:=j.r) (fun a =>
    u (by rw [entry_apply,show (source f j.s) j.r = 0 from a,map_zero])))

theorem source_nonzero (f : MvPowerSeries I k) (j : Key I) :
    entry j (source f) ≠ 0 ↔ j.s = ∅ ∧ j.r = 1 ∧ coeff j.e f ≠ 0 := by
  rw [source_coeff]
  split
  · rename_i h
    simp [h.1,h.2]
  rename_i h
  exact ⟨fun u => (u rfl).elim, fun e => (h ⟨e.1,e.2.1⟩).elim⟩

theorem source_ext {f g : MvPowerSeries I k} :
    source f = source g ↔ f = g := by
  constructor
  · intro h
    have e := congrArg H h
    rwa [source_H,source_H,neg_inj] at e
  exact congrArg source

theorem source_support [Fintype I] {f : MvPowerSeries I k} {j : Key I}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (h : entry j (source f) ≠ 0) :
    j.s = ∅ ∧ j.r = 1 ∧ 3 ≤ j.e.degree ∧ coeff j.e f ≠ 0 := by
  obtain ⟨s,r,c⟩ := (source_nonzero f j).mp h
  exact ⟨s,r,le_of_not_gt (fun u => c (Characteristic.Unfold.Smith.cubic hf j.e u)),c⟩

#print axioms source_at
#print axioms source_coeff
#print axioms source_nonzero
#print axioms source_ext
#print axioms source_support
end HigherReconstruction.OddRoof.DiscChart.Weight
