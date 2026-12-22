import HigherReconstruction.OddRoofFlowTriangle
/-! Evaluation at one and all homogeneous Taylor coefficients.
The cut for the remainder is uniform in the prefix. -/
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


theorem expand_uniform (ha : Weight.Stream W 1 a) (hx : x ∈ Weight.Pos k I W 1)
    (h : Weight.Reaches W 1 a x) (n m : ℕ) :
    ∃ N : ℕ, ∀ (u : Word k I) (r : ℤ), Bound W r u → ∀ t ≥ N,
      T.U (u++List.replicate n (1,x)) - ∑ j ∈ range t, T.expand a n u j ∈
        tail P .even (W:ℤ) ((m:ℤ)+1) (out u) := by
  induction n with
  | zero =>
    refine ⟨1,fun u _ _ t ht => ?_⟩
    rw [List.replicate_zero,List.append_nil]
    simp [expand,show 0 < t by omega]
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := ha.tends m
    obtain ⟨L,hL⟩ := h m
    refine ⟨N+M+L,fun u r hu t ht => ?_⟩
    have e := T.slot_cut ha hx hu t n m (hL t (by omega))
    simp only [expand]
    rw [triangle (fun i j => T.expand a n (u++[(1,a i)]) j)]
    let B := tail P .even (W:ℤ) ((m:ℤ)+1) (out u)
    have trans : ∀ {x y z : Arrays P}, x-y ∈ B → y-z ∈ B → x-z ∈ B := by
      intro _ _ _ he hf
      simpa only [sub_add_sub_cancel] using B.add_mem he hf
    apply trans e
    rw [← sum_sub_distrib]
    apply B.sum_mem
    intro i _
    by_cases hi : M ≤ i
    · have h' := hu.snoc (show 1 ≤ (m:ℤ)+1 by omega) (hM i hi)
      have := hu.nonneg
      apply B.sub_mem
      · have q := T.estimate_more h' hx n
        rw [out_next] at q
        exact tail_mono P (by omega) q
      apply B.sum_mem
      intro j _
      have q := T.expand_estimate ha h' n j
      rw [out_next] at q
      exact tail_mono P (by omega) q
    have e' := hN _ _ (hu.again (ha.pos i)) (t-i) (by omega)
    rwa [out_next] at e'

theorem expand_finish (ha : Weight.Stream W 1 a) (hx : x ∈ Weight.Pos k I W 1)
    (h : Weight.Reaches W 1 a x) (n : ℕ) (hu : Bound W r u) :
    Reaches P .even (W:ℤ) (out u) (T.expand a n u) (T.U (u++List.replicate n (1,x))) := by
  intro m
  obtain ⟨N,hN⟩ := T.expand_uniform ha hx h n m
  exact ⟨N,hN u r hu⟩

#print axioms expand_uniform
#print axioms expand_finish
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
