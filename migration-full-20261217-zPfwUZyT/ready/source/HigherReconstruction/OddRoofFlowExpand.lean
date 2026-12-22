import HigherReconstruction.OddRoofFlowSeries
/-! Finite Cauchy coefficients at fixed Taylor arity. The eventual
bound is uniform in the prefix, including its length. -/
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


namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


def expand (a : ℕ → LP k I) : ℕ → Word k I → ℕ → Arrays P
  | 0, u, t => if t = 0 then T.U u else 0
  | n+1, u, t => ∑ i ∈ range (t+1), expand a n (u++[(1,a i)]) (t-i)

omit [CharZero k] in
theorem expand_start (a : ℕ → LP k I) (n : ℕ) (u : Word k I) :
    T.expand a n u 0 = T.U (u++List.replicate n (1,a 0)) := by
  induction n generalizing u with
  | zero => simp [expand]
  | succ n ih => simp [expand,ih,List.replicate_succ]

omit [CharZero k] in
theorem estimate_more (hu : Bound W r u) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    T.U (u++List.replicate n (1,x)) ∈ tail P .even (W:ℤ) (r+n) (out u) := by
  have h := T.estimate (hu.concat (Bound.repeat hx n))
  rwa [out_repeat] at h

omit [CharZero k] in
theorem expand_estimate (ha : Weight.Stream W 1 a) (hu : Bound W r u) (n t : ℕ) :
    T.expand a n u t ∈ tail P .even (W:ℤ) (r+n) (out u) := by
  induction n generalizing u r t with
  | zero =>
    simp only [expand,Nat.cast_zero,add_zero]
    split
    · exact T.estimate hu
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [expand]
    apply Submodule.sum_mem
    intro i _
    have h := ih (hu.again (ha.pos i)) (t-i)
    rw [out_next,show r+1+(n:ℤ) = r+↑(n+1:ℕ) by omega] at h
    exact h

omit [CharZero k] in
theorem expand_late (ha : Weight.Stream W 1 a) (n m : ℕ) :
    ∃ N : ℕ, ∀ (u : Word k I) (r : ℤ), Bound W r u → ∀ t ≥ N,
      T.expand a n u t ∈ tail P .even (W:ℤ) ((m:ℤ)+1) (out u) := by
  induction n with
  | zero =>
    refine ⟨1,fun _ _ _ t ht => ?_⟩
    rw [expand,if_neg (by omega)]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := ha.tends m
    refine ⟨N+M,fun u r hu t ht => ?_⟩
    rw [expand]
    apply Submodule.sum_mem
    intro i _
    by_cases h : M ≤ i
    · have h₁ := T.expand_estimate ha
        (hu.snoc (show 1 ≤ (m:ℤ)+1 by omega) (hM i h)) n (t-i)
      rw [out_next] at h₁
      have := hu.nonneg
      exact tail_mono P (by omega) h₁
    have h₂ := hN _ _ (hu.again (ha.pos i)) (t-i) (by omega)
    rwa [out_next] at h₂

#print axioms expand_start
#print axioms estimate_more
#print axioms expand_estimate
#print axioms expand_late
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
