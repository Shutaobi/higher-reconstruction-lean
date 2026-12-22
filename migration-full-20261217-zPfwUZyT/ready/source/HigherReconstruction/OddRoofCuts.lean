import HigherReconstruction.OddRoofTrail

/-! Evaluate the real signed boundary on the prism. The two residual
cuts are respectively a prefix consisting of one letter and a terminal
unit at the end of the transformed word. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

def consume (a b : Fn k (E P)) : Biwords k (E P) →ₗ[k] A P :=
  (TensorProduct.lift (d P).mul).comp (TensorProduct.map a b)

theorem consume_zero (a b : Fn k (E P)) (x y : W P) :
    consume P a b (x ⊗ₜ[k] y) = (d P).mul (a x) (b y) := by
  rw [consume,LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul]

theorem conv_U (i : Bool) (a b : Fn k (E P)) (w : List (E P)) :
    DiagonalBar.conv (d P) a b (U P i (word w)) =
      DiagonalBar.conv (d P) (a.comp (U P i)) b (word w) + consume P a b (trail P i w) := by
  rw [DiagonalBar.conv,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_U,map_add,map_add,
    ← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _),
    ← TensorProduct.map_comp,LinearMap.comp_id]
  rfl

theorem consume_right (i : Bool) (a : Fn k (E P)) (w : List (E P)) :
    consume P a corestrict (trail P i w) =
      (d P).mul (a (framed P i w)) (q P (lastState i w)) := by
  have h : TensorProduct.map a (corestrict (k:=k) (A:=E P)) =
      (TensorProduct.map a LinearMap.id).comp (TensorProduct.map LinearMap.id corestrict) := by
    rw [← TensorProduct.map_comp,LinearMap.comp_id,LinearMap.id_comp]
  rw [consume,LinearMap.comp_apply,h,LinearMap.comp_apply,trail_right,TensorProduct.map_tmul,
    TensorProduct.lift.tmul,LinearMap.id_apply]

theorem consume_left (i : Bool) (p : ℤ) (f : Fn k (E P)) (a : E P) (w : List (E P)) :
    consume P ((θ (gr P) p).comp corestrict) f (trail P i (a::w)) =
      (d P).mul (θ (gr P) p (Y P i (first i a) (atom P a))) (f (U P (first i a) (word w))) := by
  have h : TensorProduct.map ((θ (gr P) p).comp corestrict) f =
      (TensorProduct.map (θ (gr P) p) f).comp (TensorProduct.map corestrict LinearMap.id) := by
    rw [← TensorProduct.map_comp,LinearMap.comp_id]
  rw [consume,LinearMap.comp_apply,h,LinearMap.comp_apply,trail_left,
    TensorProduct.map_tmul,TensorProduct.lift.tmul]

theorem consume_nil (i : Bool) (p : ℤ) (f : Fn k (E P)) :
    consume P ((θ (gr P) p).comp corestrict) f (trail P i []) = 0 := by
  rw [trail,consume_zero,LinearMap.comp_apply,core_one,map_zero,map_zero,LinearMap.zero_apply]

theorem conv_right (i : Bool) (f : Fn k (E P)) (w : List (E P)) :
    DiagonalBar.conv (d P) ((θ (gr P) 1).comp f) corestrict (U P i (word w)) =
      DiagonalBar.conv (d P) ((θ (gr P) 1).comp (f.comp (U P i))) corestrict (word w) +
      (d P).mul (θ (gr P) 1 (f (framed P i w))) (q P (lastState i w)) := by
  rw [conv_U,consume_right]
  rfl

theorem conv_left (i : Bool) (p : ℤ) (f : Fn k (E P)) (w : List (E P)) :
    DiagonalBar.conv (d P) ((θ (gr P) p).comp corestrict) f (U P i (word w)) =
      (d P).mul (θ (gr P) p (q P i)) (f (word w)) +
      consume P ((θ (gr P) p).comp corestrict) f (trail P i w) := by
  rw [conv_U,LinearMap.comp_assoc,U_empty,Twist.empty_map,Twist.conv_empty_left]

#print axioms conv_U
#print axioms conv_right
#print axioms conv_left
#print axioms consume_left
end Prism
end Taylor
end HigherReconstruction.OddRoof
