import HigherReconstruction.OddRoofPolyComplete
import HigherReconstruction.OddRoofPolyJet
/-! Polynomial intervals are polynomial at every weight quotient, not
necessarily polynomial with any global degree bound. Here the inverse
limit is an actual submodule of the dependent product. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] {W : ℕ} {d : ℤ}

structure Stream (W : ℕ) (d : ℤ) (a : ℕ → Poly k I) : Prop where
  pos : ∀ n, a n ∈ Pos k I W d
  tends : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, a n ∈ space k I W d ((m:ℤ)+1)

theorem stream_iff {a : ℕ → Poly k I} : Stream W d a ↔ Time W d a := by
  constructor
  · intro h
    refine ⟨fun n => (mem_space.mp (h.pos n)).1,fun n => (mem_space.mp (h.pos n)).2,fun c => ?_⟩
    obtain ⟨N,hN⟩ := h.tends c.toNat
    exact ⟨N,fun n hn => (mem_space.mp (space_mono (show c ≤ (c.toNat:ℤ)+1 by omega)
      (hN n hn.le))).2⟩
  · intro h
    refine ⟨fun n => mem_space.mpr ⟨h.degree n,h.positive n⟩,fun m => ?_⟩
    obtain ⟨N,hN⟩ := h.finite ((m:ℤ)+1)
    exact ⟨N+1,fun n hn => mem_space.mpr ⟨h.degree n,hN n hn⟩⟩

def coeffSpace (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) : Submodule k (ℕ → Poly k I) where
  carrier := {a | Stream W d a}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _,fun _ => ⟨0,fun _ _ => Submodule.zero_mem _⟩⟩
  add_mem' := by
    rintro x y ⟨px,hx⟩ ⟨py,hy⟩
    refine ⟨fun n => Submodule.add_mem _ (px n) (py n),fun m => ?_⟩
    obtain ⟨i,hi⟩ := hx m
    obtain ⟨l,hl⟩ := hy m
    exact ⟨max i l,fun n hn =>
      Submodule.add_mem _ (hi n ((le_max_left _ _).trans hn)) (hl n ((le_max_right _ _).trans hn))⟩
  smul_mem' := by
    rintro c x ⟨px,hx⟩
    refine ⟨fun n => Submodule.smul_mem _ c (px n),fun m => ?_⟩
    obtain ⟨i,hi⟩ := hx m
    exact ⟨i,fun n hn => Submodule.smul_mem _ c (hi n hn)⟩

#print axioms stream_iff
#print axioms coeffSpace
end HigherReconstruction.OddRoof.DiscChart.Weight
