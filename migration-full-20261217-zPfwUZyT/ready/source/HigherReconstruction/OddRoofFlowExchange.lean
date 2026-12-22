import HigherReconstruction.OddRoofFlowTotal
/-! Summing the Taylor arity before or after the time parameter
gives the same endpoint. Only finitely many arities enter each
quotient; there is no uniform bound on the full polynomial degree. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


theorem eventuallyFinite {C : ℕ → ℕ → Prop} (m : ℕ) (h : ∀ i, ∃ N : ℕ, ∀ t ≥ N, C i t) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ i ∈ range m, C i t := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := h m
    refine ⟨max M N,fun t ht i hi => ?_⟩
    rw [range_add_one,mem_insert] at hi
    rcases hi with h|h
    · rw [h]
      exact hN t (by omega)
    exact hM t (by omega) i h

variable {p : ℤ} {f : ℕ → ℕ → Arrays P} {v : ℕ → Arrays P}

def sumIn (P : Palette k I) (W : ℕ) (p : ℤ) (f : ℕ → ℕ → Arrays P) (t : ℕ) :=
  total P W p (fun i => f i t)

theorem sumIn_adic (hs : ∀ t, Growing P W p (fun i => f i t))
    (ht : ∀ i, Adic P .even (W:ℤ) p (f i)) :
    Adic P .even (W:ℤ) p (sumIn P W p f) := by
  refine ⟨fun t => (hs t).spec.1,fun m => ?_⟩
  obtain ⟨N,hN⟩ := eventuallyFinite (C:=fun i t => f i t ∈ tail P .even (W:ℤ) ((m:ℤ)+1) p)
    m (fun i => (ht i).tends m)
  refine ⟨N,fun t e => ?_⟩
  let B := tail P .even (W:ℤ) ((m:ℤ)+1) p
  have h := B.sum_mem (t:=range m) (f:=fun i => f i t) (hN t e)
  simpa only [sub_add_cancel] using B.add_mem ((hs t).cut m) h

theorem sumIn_finish (hs : ∀ t, Growing P W p (fun i => f i t))
    (hv : Growing P W p v) (he : ∀ i, Reaches P .even (W:ℤ) p (f i) (v i)) :
    Reaches P .even (W:ℤ) p (sumIn P W p f) (total P W p v) := by
  intro m
  let B := tail P .even (W:ℤ) ((m:ℤ)+1) p
  obtain ⟨N,hN⟩ := eventuallyFinite (C:=fun i t => v i - ∑ j ∈ range t, f i j ∈ B)
    m (fun i => he i m)
  refine ⟨N,fun t e => ?_⟩
  have h := B.sum_mem (t:=range m) (f:=fun i => v i - ∑ j ∈ range t, f i j) (hN t e)
  rw [sum_sub_distrib,sum_comm (f:=fun i j => f i j)] at h
  have v' := B.sum_mem (t:=range t)
    (f:=fun j => sumIn P W p f j - ∑ i ∈ range m, f i j) (fun j _ => (hs j).cut m)
  rw [sum_sub_distrib] at v'
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using
    B.sub_mem (B.add_mem (hv.cut m) h) v'

#print axioms eventuallyFinite
#print axioms sumIn_adic
#print axioms sumIn_finish
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
