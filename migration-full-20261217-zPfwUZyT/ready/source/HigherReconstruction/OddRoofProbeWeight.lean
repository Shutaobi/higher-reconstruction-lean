import HigherReconstruction.OddRoofProbeBlocks
/-! Insert one genuine Schouten binary term or form the target
bracket of two Taylor terms. In either case the combined output
has degree one higher and retains every input weight. -/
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

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Probe
open scoped Classical
variable {n : ℕ} {p d : Fin n → ℤ} {s : Finset (Fin n)}
    {x : Fin n → LP k I} {i : Fin n} {r b : ℤ} {u v : Word k I}
variable (T : Series P W) (o : Weight.Labels I)

theorem combine_out (o : Weight.Labels I) (a c : Letter k I) (v : Word k I) :
    out (combine o a c :: v) = out [a,c] + out v := by
  simp only [out,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,shift,combine]
  omega

theorem Fits.compose (h : Fits W p d x) (i j : Fin n) :
    Bound W (d i+d j) [combine o (typed p x i) (typed p x j)] := by
  apply Bound.one
  · exact Submodule.smul_mem _ _ (Weight.bracket_space o (h i).2 (h j).2)
  have := (h i).1
  have := (h j).1
  omega

theorem Fits.in_list (h : Fits W p d x) (l : List (Fin n)) (hv : Bound W b v) :
    T.incoming o (l.map (typed p x)) v ∈
      tail P .even W ((l.map d).sum + b) (out (l.map (typed p x)) + out v) := by
  match l with
  | [] | [_] | _::_::_::_ => exact Submodule.zero_mem _
  | [i,j] =>
    have h' := T.estimate ((h.compose o i j).concat hv)
    simp only [List.singleton_append,combine_out] at h'
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h'

theorem Fits.in_block (h : Fits W p d x) (s : Finset (Fin n)) :
    T.incoming o (part (typed p x) s) (part (typed p x) sᶜ) ∈
      tail P .even W (∑ i, d i) (output p univ + 1) := by
  rw [← sum_add_sum_compl s d,← output_add p s,← part_grade p x s,← part_grade p x sᶜ]
  rw [order_sum s d]
  exact h.in_list T o (order s) (h.block sᶜ)

theorem Fits.out_block (h : Fits W p d x) (s : Finset (Fin n)) :
    T.outgoing (part (typed p x) s) (part (typed p x) sᶜ) ∈
      tail P .even W (∑ i, d i) (output p univ + 1) := by
  rw [← sum_add_sum_compl s d,← output_add p s,← part_grade p x s,← part_grade p x sᶜ]
  exact Submodule.smul_mem _ _ (tail_bracket P (T.estimate (h.block s))
    (T.estimate (h.block sᶜ)))

#print axioms combine_out
#print axioms Fits.compose
#print axioms Fits.in_list
#print axioms Fits.in_block
#print axioms Fits.out_block
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
