import HigherReconstruction.OddRoofPaths

/-! Prism chain identity. The terms where a bar face hits the inserted q
cancel in pairs. Faces entirely to its left or right telescope with the
actual linear bar differential, including all multiplication coefficients. -/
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
open scoped TensorProduct
variable (P : Palette k I)

theorem left_tail (i : Bool) (a : E P) (v : W P) :
    left (d P) (X P i (first i a) (atom P a)) (tailMap P (first i a) v) =
      koszulSign k (bit i) • tailMap P i (left (d P) (θ (gr P) 1 (atom P a)) v) := by
  induction v using word_ind with
  | zero => simp
  | add u v h j => rw [map_add,map_add,h,j,map_add,map_add,smul_add]
  | smul r w h => rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  | basis w =>
    cases w with
    | nil => rw [word_nil,tail_one,map_zero,left_one,map_zero,smul_zero]
    | cons b w =>
      rw [basis_cons,tail_cons,basis,left_apply,left_apply,tail_product,XY,map_smul,smul_mul_assoc]

theorem left_U (i : Bool) (a : E P) (v : W P) :
    left (d P) (X P i (first i a) (atom P a)) (U P (first i a) v) =
      koszulSign k (bit i) • left (d P) (q P i) (basis P a * v) +
      koszulSign k (bit i) • tailMap P i (left (d P) (θ (gr P) 1 (atom P a)) v) := by
  rw [split P (first i a) v,map_add,left_tail,basis,left_apply,left_apply,remove_q,
    map_smul,smul_mul_assoc]

theorem right_U (i : Bool) (a : E P) (v : W P) :
    letter (X P i (first i a) (atom P a)) *
      (-(koszulSign k (bit (first i a)) • U P (first i a) v)) =
    koszulSign k (bit i) • tailMap P i (letter (θ (gr P) 1 (atom P a)) * v) := by
  rw [tail_theta,← smul_mul_assoc,← map_smul (letter (k:=k) (A:=E P)),Y_theta,map_neg,map_smul,neg_mul,
    smul_mul_assoc,mul_neg,mul_smul_comm]

theorem bar_first (x : A P) (v : W P) :
    (d P).b (letter x * v) =
      -left (d P) (θ (gr P) 1 x) v - letter (θ (gr P) 1 x) * (d P).b v := by
  have z : (d P).d = 0 := rfl
  rw [b_first,z,LinearMap.zero_apply,map_zero,zero_mul,neg_zero,zero_sub]

theorem bar_q (i : Bool) (v : W P) :
    (d P).b (letter (q P i) * v) =
      -(koszulSign k (bit i) • left (d P) (q P i) v) -
      koszulSign k (bit i) • (letter (q P i) * (d P).b v) := by
  rw [bar_first,theta_q,one_mul,left_smul,map_smul,smul_mul_assoc]

theorem bar_Y (i j : Bool) (x : A P) (v : W P) :
    (d P).b (letter (Y P i j x) * v) =
    left (d P) (X P i j x) v + letter (X P i j x) * (d P).b v := by
  rw [bar_first,Y_eq,map_neg,theta_twice,left_neg,neg_neg,map_neg,neg_mul,sub_neg_eq_add]

theorem tail_b (i : Bool) (a : E P) (v : W P) :
    tailMap P i ((d P).b (basis P a * v)) =
      -tailMap P i (left (d P) (θ (gr P) 1 (atom P a)) v) -
      tailMap P i (letter (θ (gr P) 1 (atom P a)) * (d P).b v) := by
  rw [basis,bar_first,map_sub,map_neg]

theorem U_chain_word (i : Bool) (w : List (E P)) :
    (d P).b (U P i (word w)) = -(koszulSign k (bit i) • U P i ((d P).b (word w))) := by
  induction w generalizing i with
  | nil =>
    have z : (d P).d = 0 := rfl
    rw [word_nil,U_one,on_letter,z,LinearMap.zero_apply,map_zero,neg_zero,RawDG.b_zero,
      map_zero,smul_zero,neg_zero]
  | cons a w ih =>
    rw [U_cons,basis_cons,map_add,bar_q,bar_Y,left_U,ih,right_U,
      split P i ((d P).b _),tail_b,smul_add,smul_sub,smul_neg]
    abel

theorem U_chain (i : Bool) (v : W P) :
    (d P).b (U P i v) = -(koszulSign k (bit i) • U P i ((d P).b v)) := by
  induction v using word_ind with
  | zero => simp
  | add u v h j => rw [map_add,map_add,h,j,map_add,map_add,smul_add,neg_add]
  | smul r w h => rw [map_smul,map_smul,h,map_smul,map_smul,smul_neg,smul_comm]
  | basis w => exact U_chain_word P i w

#print axioms left_tail
#print axioms left_U
#print axioms right_U
#print axioms U_chain
end Prism
end Taylor
end HigherReconstruction.OddRoof
