import HigherReconstruction.OddRoofFlowArrival
import HigherReconstruction.OddRoofFlowTotal
/-! The zero-form, and the one-form with the unique marked
coefficient. Both converge with the same arity cutoff. -/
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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


def pointRow (x : LP k I) (n : ℕ) : Arrays P :=
  ((Nat.factorial (n+1):k)⁻¹) • T.U (List.replicate (n+1) (1,x))

def alphaRow (a : ℕ → LP k I) (n t : ℕ) : Arrays P :=
  ((Nat.factorial (n+1):k)⁻¹) • T.expand a (n+1) [] t

def betaRow (a b : ℕ → LP k I) (n t : ℕ) : Arrays P :=
  ((Nat.factorial n:k)⁻¹) • ∑ i ∈ range (t+1), T.expand a n [(0,b i)] (t-i)

theorem point_grows (hx : x ∈ Weight.Pos k I W 1) : Growing P W 1 (T.pointRow x) := by
  intro n
  apply Submodule.smul_mem
  have h := T.estimate_more Bound.empty hx (n+1)
  simpa only [out_nil,List.nil_append,zero_add,Nat.cast_succ] using h

theorem alpha_grows (ha : Weight.Stream W 1 a) (t : ℕ) :
    Growing P W 1 (fun n => T.alphaRow a n t) := by
  intro n
  apply Submodule.smul_mem
  have h := T.expand_estimate ha Bound.empty (n+1) t
  simpa only [out_nil,zero_add,Nat.cast_succ] using h

theorem beta_grows (ha : Weight.Stream W 1 a) (hb : Weight.Stream W 0 b) (t : ℕ) :
    Growing P W 0 (fun n => T.betaRow a b n t) := by
  intro n
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  have h := T.expand_estimate ha (Bound.one (hb.pos i) le_rfl) n (t-i)
  rwa [out_one,add_comm] at h

theorem alpha_adic (ha : Weight.Stream W 1 a) (n : ℕ) :
    Adic P .even (W:ℤ) 1 (T.alphaRow a n) := by
  refine ⟨fun t => (T.alpha_grows ha t).adic.pos n,fun m => ?_⟩
  obtain ⟨N,hN⟩ := T.expand_late ha (n+1) m
  refine ⟨N,fun t ht => ?_⟩
  apply Submodule.smul_mem
  have h := hN _ _ Bound.empty t ht
  rwa [out_nil] at h

theorem beta_adic (ha : Weight.Stream W 1 a) (hb : Weight.Stream W 0 b) (n : ℕ) :
    Adic P .even (W:ℤ) 0 (T.betaRow a b n) := by
  refine ⟨fun t => (T.beta_grows ha hb t).adic.pos n,fun m => ?_⟩
  obtain ⟨N,hN⟩ := T.expand_late ha n m
  obtain ⟨M,hM⟩ := hb.tends m
  refine ⟨N+M,fun t ht => ?_⟩
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  by_cases hi : M ≤ i
  · have h := T.expand_estimate ha (Bound.one (hM i hi) (by omega)) n (t-i)
    rw [out_one] at h
    exact tail_mono P (by omega) h
  have h := hN _ _ (Bound.one (hb.pos i) le_rfl) (t-i) (by omega)
  rwa [out_one] at h

theorem row_start (a : ℕ → LP k I) (n : ℕ) : T.alphaRow a n 0 = T.pointRow (a 0) n := by
  rw [alphaRow,pointRow,expand_start,List.nil_append]

theorem row_finish (ha : Weight.Stream W 1 a) (hx : x ∈ Weight.Pos k I W 1)
    (h : Weight.Reaches W 1 a x) (n : ℕ) :
    Reaches P .even (W:ℤ) 1 (T.alphaRow a n) (T.pointRow x n) := by
  intro m
  obtain ⟨N,hN⟩ := T.expand_finish ha hx h (n+1) Bound.empty m
  refine ⟨N,fun t ht => ?_⟩
  have e := hN t ht
  rw [out_nil,List.nil_append] at e
  simp only [alphaRow,pointRow,← smul_sum,← smul_sub]
  exact Submodule.smul_mem _ _ e

#print axioms point_grows
#print axioms alpha_grows
#print axioms beta_grows
#print axioms alpha_adic
#print axioms beta_adic
#print axioms row_start
#print axioms row_finish
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
