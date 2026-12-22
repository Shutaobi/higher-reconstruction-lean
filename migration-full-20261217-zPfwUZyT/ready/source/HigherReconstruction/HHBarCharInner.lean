import HigherReconstruction.HHBarCharOrderedHomotopy
import HigherReconstruction.HHBarCharBiTest

/-!
A *finite* gauge for the bar bimodule of a cubic twist.
First insert a homogeneous zero-ary operation strictly between the
two outer factors, not before the left or after the right action.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000


def odd (g : A → ℤ) (x : L k A) : Op k A :=
  put g 0 x - LinearMap.mulLeft k (letter x) - LinearMap.mulRight k (letter x)

def even (g : A → ℤ) (y : L k A) : Op k A :=
  LinearMap.mulLeft k (letter y) + (LinearMap.mulRight k (letter y)).comp (parity g) -
    put g (-1) y

theorem odd_apply (g : A → ℤ) (x : L k A) (w : V k A) :
    odd g x w = put g 0 x w - letter x*w - w*letter x := rfl

theorem even_apply (g : A → ℤ) (y : L k A) (w : V k A) :
    even g y w = letter y*w + parity g w*letter y - put g (-1) y w := rfl

theorem p_first (x a : L k A) (w : V k A) :
    put g (-1) x (letter a * w) =
      letter x * (letter a*w) - letter (θ g 1 a) * put g (-1) x w := by
  induction a using letter_ind with
  | zero => simp
  | add a b h j =>
    simp only [map_add,add_mul,mul_add,h,j]
    abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,mul_smul_comm,h,smul_sub]
  | basis i =>
    rw [theta_grade _ (atom_grade g i),one_mul,← neg_sign,
      map_smul,smul_mul_assoc,neg_smul,sub_neg_eq_add,letter₀,letter_single,
      one_smul,put_prepend,neg_one_mul]
    rw [show koszulSign k (-g i) = koszulSign k (g i) by
      unfold koszulSign; split <;> split <;> first | rfl | omega]

theorem ind_first {P : V k A → Prop} (x : V k A)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ a : k, ∀ v : V k A, P v → P (a • v))
    (empty : P 1) (cons : ∀ a : L k A, ∀ w : V k A, P w → P (letter a * w)) : P x := by
  induction x using word_ind with
  | zero => exact zero
  | add u v h j => exact add u v h j
  | smul r w h => exact smul _ _ h
  | basis u =>
    induction u with
    | nil => rw [word_nil];exact empty
    | cons i u h =>
      have a := cons (letter₀ k i) _ h
      rw [letter₀,letter_single,one_smul,←word_append] at a
      exact a

theorem p_last (x a : L k A) (w : V k A) :
    put g (-1) x (w * letter a) = put g (-1) x w * letter a +
      parity g (w*letter a) * letter x := by
  induction w using ind_first with
  | zero => simp
  | add u v h j =>
    simp only [map_add,add_mul,h,j]
    abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_add]
  | empty =>
    rw [one_mul,put_one]
    have e := parity_first g a (1 : V k A)
    rw [mul_one,parity_one,mul_one] at e
    simpa only [mul_one,put_one,e,neg_mul,sub_eq_add_neg] using
      p_first (g:=g) x a 1
  | cons b w ih =>
    rw [mul_assoc,p_first,ih,parity_first,p_first x b w]
    simp only [mul_assoc,sub_mul,mul_add,neg_mul]
    abel

theorem q_last (x a : L k A) (w : V k A) :
    put g 0 x (w * letter a) = put g 0 x w * letter a + (w*letter a)*letter x := by
  induction w using ind_first with
  | zero => simp
  | add u v h j =>
    simp only [map_add,add_mul,h,j];abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_add]
  | empty =>
    rw [one_mul,put_one]
    simpa only [mul_one,put_one] using put_letter_mul g x a 1
  | cons b w ih =>
    rw [mul_assoc,put_letter_mul,ih,put_letter_mul g x b w]
    simp only [mul_assoc,add_mul,mul_add,add_assoc]

theorem odd_cell (x a b : L k A) (w : V k A) :
    odd g x (letter a*w*letter b) = letter a*put g 0 x w*letter b := by
  rw [odd_apply,q_last,put_letter_mul]
  simp only [mul_assoc,add_mul]
  abel

theorem even_cell (x a b : L k A) (w : V k A) :
    even g x (letter a*w*letter b) = letter (θ g 1 a)*put g (-1) x w*letter b := by
  rw [even_apply,p_last,p_first]
  simp only [mul_assoc,sub_mul]
  abel

theorem odd_letter (x a : L k A) : odd g x (letter a) = 0 := by
  rw [odd_apply,← one_mul (letter a),q_last,put_one,one_mul];abel

theorem even_letter (x a : L k A) : even g x (letter a) = 0 := by
  rw [even_apply,← one_mul (letter a),p_last,put_one,one_mul];abel

#print axioms odd_cell
#print axioms even_cell
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
