import HigherReconstruction.OddRoofDiagonal
import HigherReconstruction.OddRoofDilate
/-! Literal covariance of full Taylor transfer and the even unfolding.
The basis matrix is the one induced by L, not a hypothetical matrix
having the correct first derivative. Positive and negative input periods
cancel out of the finite-coordinate formula. -/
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

variable (P : Palette k I) (R : Palette k J)

abbrev letterEquiv : Letters k (P.S × ℤ) ≃ₗ[k] Letters k (R.S × ℤ) :=
  letters L P R

theorem coordinate_value (n : ℤ) (x : Letters k P.S) :
    letterEquiv L P R (place n x) =
      ((evenScalar L)^n).val • place n (finiteLinear L P R x) :=
  value L P R n x

theorem move_coefficient (n : ℤ) (x : Letters k P.S) :
    letterEquiv L P R (move false P.g n x) =
      move false R.g n (dilate R.g n (evenScalar L) (finiteLinear L P R x)) :=
  move_letters L P R n x

theorem homogeneous_word (w : List (E P)) :
    diagonal (letterEquiv L P R).toLinearMap (word w) ∈
      Homogeneous k (wt false R.g) (degree (wt false P.g) w) := by
  change (diagonal (letterEquiv L P R).toLinearMap).toLinearMap (word w) ∈ _
  rw [← Unary.Taylor.diagonal_expand]
  exact expand_word_grade _ _ _
    (Unary.Taylor.strict_graded _ (Unary.Taylor.linear_weight P.evenFrame R.evenFrame L)) _

theorem forget_diagonal (w : List (E P)) :
    diagonal forget (diagonal (letterEquiv L P R).toLinearMap (word w)) =
      ((evenScalar L)^((w.map Prod.snd).sum)).val •
        diagonal (finiteLinear L P R).toLinearMap (word (w.map Prod.fst)) := by
  change ((diagonal (forget (k:=k) (A:=R.S))).comp
      (diagonal (letterEquiv L P R).toLinearMap)) (word w) = _
  rw [diagonal_comp]
  refine scaled_diagonal _ _ _ ?_ _
  intro a i
  change forget (letterEquiv L P R (Finsupp.single (a,i) 1)) = _
  rw [← place_single,coordinate_value,map_smul,forget_place]
  rfl

def finiteTransfer (δ : ℤ) (F : Co k R.S) (w : List P.S) : Letters k P.S :=
  (finiteLinear L P R).symm
    (dilate R.g (degree P.g w + δ) (evenScalar L)⁻¹
      (taylor F (diagonal (finiteLinear L P R).toLinearMap (word w))))

theorem full_transfer (δ : ℤ) (F : Co k R.S) :
    Unary.Taylor.transfer (letterEquiv L P R) (lift false R.g R.g δ F) =
      lift false P.g P.g δ (finiteTransfer L P R δ F) := by
  funext w
  apply (letterEquiv L P R).injective
  rw [Unary.Taylor.transfer,LinearEquiv.apply_symm_apply,
    lifted_taylor R.g R.g δ F (homogeneous_word L P R w),forget_diagonal,
    map_smul,show lift false P.g P.g δ (finiteTransfer L P R δ F) w =
      move false P.g (degree (wt false P.g) w + δ) (finiteTransfer L P R δ F (w.map Prod.fst)) by
      rw [lift,Unfold.even_sign,one_smul],move_coefficient,finiteTransfer,
    LinearEquiv.apply_symm_apply]
  have e : degree (wt false P.g) w + δ = degree P.g (w.map Prod.fst) + δ + 2*(w.map Prod.snd).sum := by
    rw [degree_wt]
    exact add_right_comm _ _ _
  rw [e,cancel_chars]

theorem operation_transfer (Y : Graph.Network R) :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (operations R Y false) =
      lift false P.g P.g 1 (finiteTransfer L P R 1 Y.m) :=
  full_transfer L P R 1 Y.m

theorem endpoint_transfer (Y : Graph.Network R) :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (evenPoint R Y) =
      lift false P.g P.g 1 (finiteTransfer L P R 1 Y.m) - mu₀ P := by
  rw [evenPoint,LinearRoof.transfer_sub,LinearRoof.even_transfer_mu,operation_transfer]

#print axioms homogeneous_word
#print axioms forget_diagonal
#print axioms full_transfer
#print axioms endpoint_transfer
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
