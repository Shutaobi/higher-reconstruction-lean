import HigherReconstruction.HHBarCharBiDifferential

/-!
Separate left and right Leibniz identities, including the minus sign
introduced by the suspension of the last letter.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

theorem parity_last (g : A → ℤ) (a : L k A) (w : V k A) :
    parity g (w * letter a) = -(parity g w * letter (θ g 1 a)) := by
  induction w using word_ind with
  | zero => simp
  | add x y h j => simp only [map_add,add_mul,h,j,neg_add]
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_neg]
  | basis v =>
    induction v with
    | nil =>
      rw [word_nil,one_mul,parity_one,one_mul,← mul_one (letter a),parity_first,
        parity_one,mul_one]
    | cons i v h =>
      rw [show word (k:=k) (i::v) = letter (letter₀ k i) * word v by
        rw [letter₀,letter_single,one_smul,← word_append];rfl,
        mul_assoc,parity_first,h,parity_first,neg_mul,mul_neg,mul_assoc]

theorem b_left (x : L k A) (w : V k A) :
    D.b (left D x w) = -(left D (D.d x) w) + left D (θ g 1 x) (D.b w) := by
  induction w using by_first with
  | zero => simp
  | add a b h j => simp only [map_add,h,j]; abel
  | smul r i h => simp only [map_smul,h,smul_neg,smul_add]
  | empty => rw [left_one,left_one,D.b_zero,map_zero,map_zero,neg_zero,add_zero]
  | cons a w =>
    rw [left_apply,left_apply,b_first,b_first,leibniz,theta_mul]
    simp only [map_add,map_sub,map_neg,add_mul,left_apply,left_comp]
    abel

theorem b_right (x : L k A) (w : V k A) :
    D.b (right D x w) = right D x (D.b w) + right D (D.d x) (parity g w) := by
  induction w using by_last with
  | zero => simp
  | add a b h j => simp only [map_add,h,j]; abel
  | smul r i h => simp only [map_smul,h,smul_add]
  | empty => rw [right_one,D.b_zero,parity_one,map_zero,map_zero,right_one,add_zero]
  | snoc w a =>
    rw [right_apply,b_last,b_last,parity_last,leibniz]
    simp only [map_add,map_sub,map_neg,mul_add,right_apply,right_comp]
    abel

theorem left_letter (x a : L k A) :
    left D x (letter a) = letter (D.mul x a) := by
  simpa only [mul_one] using left_apply D x a 1

theorem right_letter (x a : L k A) :
    right D x (letter a) = letter (D.mul a x) := by
  simpa only [one_mul] using right_apply D x 1 a

theorem core_first (a : L k A) (w : V k A) :
    corestrict (letter a * w) = counit k A w • a := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [mul_add,map_add,h,j,add_smul]
  | smul r i h => simp only [map_smul,mul_smul_comm,h,smul_eq_mul,mul_smul]
  | empty => rw [mul_one,cogenerator,map_one,one_smul]
  | cons x w =>
    rw [corestrict_atLeast_two (atLeast_mul (atLeast_letter _)
      (atLeast_mul (atLeast_letter _) (atLeast_zero w))),map_mul,counit_letter,zero_mul,zero_smul]

theorem core_last (a : L k A) (w : V k A) :
    corestrict (w * letter a) = counit k A w • a := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [add_mul,map_add,h,j,add_smul]
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_eq_mul,mul_smul]
  | empty => rw [one_mul,cogenerator,map_one,one_smul]
  | snoc w x =>
    rw [corestrict_atLeast_two (atLeast_mul
      (atLeast_mul (atLeast_zero w) (atLeast_letter _)) (atLeast_letter _)),
      map_mul,counit_letter,mul_zero,zero_smul]

theorem core_left (a : L k A) (w : V k A) :
    corestrict (left D a w) = D.mul a (corestrict w) := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]
  | smul r i h => simp only [map_smul,h]
  | empty => rw [left_one,map_zero,← word_nil,corestrict_word]; exact (map_zero _).symm
  | cons x w => rw [left_apply,core_first,core_first,map_smul]

theorem core_right (a : L k A) (w : V k A) :
    corestrict (right D a w) = D.mul (corestrict w) a := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,h,j,LinearMap.add_apply]
  | smul r i h => simp only [map_smul,h,LinearMap.smul_apply]
  | empty => rw [right_one,map_zero,← word_nil,corestrict_word];simp
  | snoc w x => rw [right_apply,core_last,core_last,map_smul,LinearMap.smul_apply]

theorem bd_left (x : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    bd D (left D x w) = left D (D.d x) w + left D (θ g 1 x) (bd D w) := by
  simp only [bd_apply,RawDG.project,LinearMap.comp_apply,b_left,map_add,map_neg,core_left,
    corestrict_atLeast_two hw,map_zero,neg_zero,zero_add,map_sub,left_letter]
  abel

theorem bd_right (x : L k A) {w : V k A} (hw : w ∈ AtLeast k A 2) :
    bd D (right D x w) = right D x (bd D w) - right D (D.d x) (parity g w) := by
  have h : corestrict (parity g w) = 0 := by
    apply corestrict_atLeast_two
    apply map_mem_of_single
    intro i hi
    change parity g (word (FreeMonoid.toList i)) ∈ AtLeast k A 2
    rw [parity_word]
    exact Submodule.smul_mem _ _ (supported_word ((Finsupp.mem_supported k _).mp hw hi))
  simp only [bd_apply,RawDG.project,LinearMap.comp_apply,b_right,map_add,core_right,h,
    map_zero,LinearMap.zero_apply,add_zero,map_sub,right_letter]
  abel

#print axioms bd_left
#print axioms bd_right
end HigherReconstruction.Characteristic.DiagonalBar
