import HigherReconstruction.DiagonalSection31CFActualFixedGridBlocks31
import HigherReconstruction.DiagonalSection31CFActualFixedGridExtend31
import HigherReconstruction.OddRoofProbeWeight

/-! The completed actual cut's two signed blocks preserve the native
fixed target tail. Source fits, shuffle degrees and bracket are the
frozen ones, not a replacement completed source. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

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
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

open Probe (Fits typed order_sum output output_add part_grade combine_out)
variable [CharZero k] {R : Table P} (hW : 1 < W) (g : FixedGuard31 W R 0 0)
variable {n : ℕ} {p ds : Fin n → ℤ} {x : Fin n → LP k I} {b : ℤ} {v : Word k I}

include g in
theorem fixedInListTail31 (o : Weight.Labels I) (h : Fits W p ds x)
    (l : List (Fin n)) (hv : Bound W b v) :
    fixedIncoming31 hW R o (l.map (typed p x)) v ∈
      tail P .fixed W ((l.map ds).sum+b) (out (l.map (typed p x))+out v) := by
  match l with
  | [] | [_] | _::_::_::_ => exact Submodule.zero_mem _
  | [i,j] =>
    have h' := fixedExtendGuard31 hW g ((h.compose o i j).concat hv)
    simp only [List.singleton_append,combine_out] at h'
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h'

include g in
theorem fixedInBlockTail31 (o : Weight.Labels I) (h : Fits W p ds x) (s : Finset (Fin n)) :
    fixedIncoming31 hW R o (part (typed p x) s) (part (typed p x) sᶜ) ∈
      tail P .fixed W (∑ i, ds i) (output p univ+1) := by
  rw [← sum_add_sum_compl s ds,← output_add p s,← part_grade p x s,← part_grade p x sᶜ]
  rw [order_sum s ds]
  exact fixedInListTail31 hW g o h (Probe.order s) (h.block sᶜ)

include g in
theorem fixedOutBlockTail31 (h : Fits W p ds x) (s : Finset (Fin n)) :
    fixedOutgoing31 hW R (part (typed p x) s) (part (typed p x) sᶜ) ∈
      tail P .fixed W (∑ i, ds i) (output p univ+1) := by
  rw [← sum_add_sum_compl s ds,← output_add p s,← part_grade p x s,← part_grade p x sᶜ]
  exact Submodule.smul_mem _ _ (tail_bracket P (fixedExtendGuard31 hW g (h.block s))
    (fixedExtendGuard31 hW g (h.block sᶜ)))

#print axioms fixedInListTail31
#print axioms fixedInBlockTail31
#print axioms fixedOutBlockTail31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
