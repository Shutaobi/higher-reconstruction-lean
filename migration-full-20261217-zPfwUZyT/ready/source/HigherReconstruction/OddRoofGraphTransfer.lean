import HigherReconstruction.OddRoofFullTransfer
import HigherReconstruction.OddRoofReweight
/-! Put the all-word descent calculation together. The actual finite
operation is obtained by scaling every r-vertex graph by c⁻ʳ and
transporting along the actual exterior GL matrix. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

open Graph
variable {T : Palette k I}

theorem changed_taylor (c : kˣ) (Y : Network T) {n : ℤ} {x : Words k T.S}
    (hx : x ∈ Homogeneous k T.g n) :
    taylor (changed c Y).m x = dilate T.g (n+1) c (taylor Y.m x) := by
  let D := taylor (changed c Y).m - (dilate T.g (n+1) c).comp (taylor Y.m)
  have h : D x = 0 := by
    apply linear_kill D (P:=fun v => degree T.g v = n) _ hx
    intro v hv
    unfold D
    rw [LinearMap.sub_apply,LinearMap.comp_apply,taylor_word,taylor_word]
    match v with
    | [] => simp
    | i::v =>
      change (changed c Y).m (i::v) - dilate T.g (n+1) c (Y.m (i::v)) = 0
      rw [changed_m,hv,sub_self]
  exact sub_eq_zero.mp h

variable (P : Palette k I) (R : Palette k J) (Y : Network R)
theorem finite_word (w : List P.S) :
    diagonal (finiteLinear L P R).toLinearMap (word w) ∈
      Homogeneous k R.g (degree P.g w) := by
  change (diagonal (finiteLinear L P R).toLinearMap).toLinearMap (word w) ∈ _
  rw [← Unary.Taylor.diagonal_expand]
  exact expand_word_grade _ _ _ (Unary.Taylor.strict_graded _ (finite_degree L P R)) _

theorem finite_graph :
    finiteTransfer L P R 1 Y.m =
      Unary.Taylor.transfer (finiteLinear L P R) (changed (evenScalar L)⁻¹ Y).m := by
  funext w
  rw [Unary.Taylor.transfer,changed_taylor _ _ (finite_word L P R w)]
  rfl

def transformed := Unary.Taylor.transfer (finiteLinear L P R) (changed (evenScalar L)⁻¹ Y).m

theorem graph_covariance :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (evenPoint R Y) =
      lift false P.g P.g 1 (transformed L P R Y) - mu₀ P := by
  rw [endpoint_transfer,finite_graph,transformed]

#print axioms changed_taylor
#print axioms finite_word
#print axioms finite_graph
#print axioms graph_covariance
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
