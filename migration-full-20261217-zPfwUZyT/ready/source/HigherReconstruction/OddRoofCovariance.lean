import HigherReconstruction.OddRoofChange
import HigherReconstruction.OddRoofTransferRel
/-! A single commutative square for the actual endpoint transfer.
No graph covariance is needed to descend this far. -/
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
namespace LinearRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))

variable (P : Palette k I) (R : Palette k J)
abbrev up : A P ≃ₗ[k] A R := Unary.Taylor.linear P.oddFrame R.oddFrame L
abbrev down : A P ≃ₗ[k] A R := Unary.Taylor.linear P.evenFrame R.evenFrame (downstairs L)

theorem up_decode (x : A P) :
    R.odd.repr.symm (up L P R x) = L.e (P.odd.repr.symm x) :=
  R.odd.repr.symm_apply_apply _

theorem down_decode (x : A P) :
    R.basic.repr.symm (down L P R x) = (downstairs L).e (P.basic.repr.symm x) :=
  R.basic.repr.symm_apply_apply _

theorem sigma_square (x : A P) :
    up L P R (push id chargeQ x) = push id chargeQ (up L P R x) := by
  apply R.odd.repr.symm.injective
  rw [up_decode,decode_sigma,decode_sigma,up_decode,sigma_comm]

theorem base_square (x : A P) :
    up L P R (push twice zeroQ x) = push twice zeroQ (down L P R x) := by
  apply R.odd.repr.symm.injective
  rw [up_decode,decode_base,decode_base,down_decode]
  exact (projected_base L _).symm

variable (Y : Graph.Network R)
abbrev upOps := Unary.Taylor.transfer (up L P R) (operations R Y true)
abbrev downOps := Unary.Taylor.transfer (down L P R) (operations R Y false)

theorem transfer_fixed : Fixed (upOps L P R Y) :=
  transfer_rel _ _ (sigma_square L P R) (network_fixed R Y).1

theorem transfer_base : rel twice zeroQ 0 (downOps L P R Y) (upOps L P R Y) :=
  transfer_rel _ _ (base_square L P R) (lifted_base Y.grade)

theorem transfer_literal : restrict P (upOps L P R Y) = downOps L P R Y :=
  determined P (transfer_base L P R Y)

theorem transfer_uncurved : upOps L P R Y [] = 0 := by
  unfold upOps Unary.Taylor.transfer
  rw [show diagonal (up L P R).toLinearMap (word []) = word [] from map_one _,
    taylor_word,map_zero]

#print axioms sigma_square
#print axioms base_square
#print axioms transfer_fixed
#print axioms transfer_literal
#print axioms transfer_uncurved
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
