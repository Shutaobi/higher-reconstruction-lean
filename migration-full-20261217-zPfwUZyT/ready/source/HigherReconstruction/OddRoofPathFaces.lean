import HigherReconstruction.OddRoofCuts
import HigherReconstruction.OddRoofSigns
import HigherReconstruction.OddRoofPathChain

/-! One initial state leaves a head error. The two starts permute under
the first-letter transition, so the sum of the errors is identically zero
including the empty word. -/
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

variable {T : Type*}

def jump (i : Bool) : List (T × ℤ) → Bool
  | [] => i
  | a::_ => first i a

def J (p : ℤ) (i : Bool) (f : Fn k (E P)) : Fn k (E P) :=
  (F P p i).comp (f.comp (U P i))

def head (p : ℤ) (i : Bool) (f : Fn k (E P)) (w : List (E P)) : A P :=
  DiagonalBar.conv (d P) ((θ (gr P) p).comp corestrict) (J P p i f) (word w)

def terminal (p : ℤ) (i : Bool) (f : Fn k (E P)) (w : List (E P)) : A P :=
  F P (p+1) i ((d P).mul (θ (gr P) 1 (f (framed P i w))) (q P (lastState i w)))

theorem head_step (p : ℤ) (i : Bool) (f : Fn k (E P)) (w : List (E P)) :
    F P (p+1) i (consume P ((θ (gr P) (p+1)).comp corestrict) f (trail P i w)) =
    head P p (jump i w) f w := by
  cases w with
  | nil =>
    rw [consume_nil,map_zero,head,word_nil,conv_one,LinearMap.comp_apply,core_one,map_zero,
      map_zero,LinearMap.zero_apply]
  | cons a w =>
    rw [consume_left,F_pass,head,jump,basis_cons,basis,conv_first]
    rfl

theorem left_boundary (p : ℤ) (i : Bool) (f : Fn k (E P)) (w : List (E P)) :
    koszulSign k p • F P (p+1) i
      (DiagonalBar.conv (d P) ((θ (gr P) (p+1)).comp corestrict) f (U P i (word w))) =
    -f (word w) + koszulSign k p • head P p (jump i w) f w := by
  rw [conv_left,map_add,smul_add,F_head,head_step]

theorem right_boundary (p : ℤ) (i : Bool) (f : Fn k (E P)) (w : List (E P)) :
    F P (p+1) i (DiagonalBar.conv (d P) ((θ (gr P) 1).comp f) corestrict (U P i (word w))) =
    -DiagonalBar.conv (d P) ((θ (gr P) 1).comp (J P p i f)) corestrict (word w) +
    terminal P p i f w := by
  have h : DiagonalBar.conv (d P) ((θ (gr P) 1).comp (J P p i f)) corestrict (word w) =
      (-(F P (p+1) i)) (DiagonalBar.conv (d P)
        ((θ (gr P) 1).comp (f.comp (U P i))) corestrict (word w)) := by
    apply Twist.move_out
    intro x y
    exact F_move P p i _ _
  rw [conv_right,map_add,h,LinearMap.neg_apply,neg_neg]
  rfl

theorem inner_boundary (p : ℤ) (i : Bool) (f : Fn k (E P)) (v : W P) :
    F P (p+1) i (f ((d P).b (U P i v))) = J P p i f ((d P).b v) := by
  rw [U_chain,map_neg,map_smul,F_bar]
  rfl

theorem boundary_J (p : ℤ) (i : Bool) (f : Fn k (E P)) (w : List (E P)) :
    boundary (d P) (p-1) (J P p i f) (word w) +
      F P (p+1) i (boundary (d P) p f (U P i (word w))) =
    f (word w) - terminal P p i f w +
      (koszulSign k p • head P p i f w - koszulSign k p • head P p (jump i w) f w) := by
  have j : koszulSign k (p-1) = -koszulSign k p := by
    rw [neg_sign,show p+1=p-1+2*1 by omega,sign_even]
  rw [boundary,boundary,sub_add_cancel,j,neg_smul,neg_smul,
    map_sub (F P (p+1) i),map_sub (F P (p+1) i),map_neg (F P (p+1) i),
    map_smul (F P (p+1) i),map_smul (F P (p+1) i),left_boundary,right_boundary,inner_boundary]
  unfold head
  abel

theorem both (p : ℤ) (f : Fn k (E P)) (w : List (E P)) :
    (boundary (d P) (p-1) (J P p false f) (word w) +
       F P (p+1) false (boundary (d P) p f (U P false (word w)))) +
    (boundary (d P) (p-1) (J P p true f) (word w) +
       F P (p+1) true (boundary (d P) p f (U P true (word w)))) =
    (f (word w) - terminal P p false f w) + (f (word w) - terminal P p true f w) := by
  rw [boundary_J,boundary_J]
  cases w with
  | nil => simp only [jump,sub_self,add_zero]
  | cons a w =>
    by_cases h : a.2%2 = 0
    · simp only [jump,first,turn,if_pos h,sub_self,add_zero]
    · simp only [jump,first,turn,if_neg h,Bool.not_true,Bool.not_false]
      abel

#print axioms left_boundary
#print axioms right_boundary
#print axioms inner_boundary
#print axioms boundary_J
#print axioms both
end Prism
end Taylor
end HigherReconstruction.OddRoof
