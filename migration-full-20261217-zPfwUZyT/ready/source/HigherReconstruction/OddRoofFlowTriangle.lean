import HigherReconstruction.OddRoofFlowExpand
/-! Interchanging the finite triangular sums and estimating the first
time-one input of a multilinear coefficient. -/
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


theorem triangle {A : Type} [AddCommMonoid A] (f : ℕ → ℕ → A) (N : ℕ) :
    (∑ t ∈ range N, ∑ i ∈ range (t+1), f i (t-i)) =
      ∑ i ∈ range N, ∑ j ∈ range (N-i), f i j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => f i (N-i)) N,
      ← add_assoc,← sum_add_distrib,
      sum_range_succ (fun i => ∑ j ∈ range (N+1-i), f i j) N]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show N+1-i = N-i+1 by omega,sum_range_succ]
    simp

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


omit [CharZero k] in
theorem slot_cut (ha : Weight.Stream W 1 a) (hx : x ∈ Weight.Pos k I W 1)
    (hu : Bound W r u) (N n m : ℕ)
    (he : x - ∑ i ∈ range N, a i ∈ Weight.space k I W 1 ((m:ℤ)+1)) :
    T.U (u++List.replicate (n+1) (1,x)) -
      ∑ i ∈ range N, T.U ((u++[(1,a i)])++List.replicate n (1,x)) ∈
      tail P .even (W:ℤ) ((m:ℤ)+1) (out u) := by
  obtain ⟨f,hf⟩ := T.slot u (List.replicate n (1,x)) 1
  have e := T.estimate_more (hu.snoc (show 1 ≤ (m:ℤ)+1 by omega) he) hx n
  rw [out_next,List.append_assoc,List.singleton_append,
    ← hf _ (Weight.space_mono (show 1 ≤ (m:ℤ)+1 by omega) he),map_sub,map_sum,hf _ hx] at e
  simp_rw [fun i => hf _ (ha.pos i)] at e
  simp only [List.replicate_succ,List.append_assoc,List.singleton_append]
  have := hu.nonneg
  exact tail_mono P (by omega) e

#print axioms triangle
#print axioms slot_cut
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
