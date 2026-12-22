import HigherReconstruction.HHBarCharTheta

/-! On two-ended words the two matrix actions do not overlap. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

def left (a : L k A) : Op k A :=
  first ((LinearMap.mul k (V k A)).compl₁₂ (letter.comp (D.mul a)) LinearMap.id)

def right (b : L k A) : Op k A :=
  last ((LinearMap.mul k (V k A)).compl₁₂ LinearMap.id (letter.comp (D.mul.flip b)))

theorem left_apply (a x : L k A) (w : V k A) :
    left D a (letter x * w) = letter (D.mul a x) * w := first_letter _ _ _

theorem right_apply (b : L k A) (w : V k A) (x : L k A) :
    right D b (w * letter x) = w * letter (D.mul x b) := last_letter _ _ _

@[simp] theorem left_one (a : L k A) : left D a 1 = 0 := first_one _
@[simp] theorem right_one (a : L k A) : right D a 1 = 0 := last_one _

theorem by_first {P : V k A → Prop} (x : V k A)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ a : k, ∀ v : V k A, P v → P (a • v))
    (empty : P 1) (cons : ∀ a : L k A, ∀ w : V k A, P (letter a * w)) : P x := by
  induction x using word_ind with
  | zero => exact zero
  | add u v h j => exact add u v h j
  | smul r i h => exact smul _ _ h
  | basis w =>
    cases w with
    | nil => exact empty
    | cons i w =>
      have h := cons (letter₀ k i) (word w)
      rw [letter₀,letter_single,one_smul,← word_append] at h
      exact h

theorem by_last {P : V k A → Prop} (x : V k A)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ a : k, ∀ v : V k A, P v → P (a • v))
    (empty : P 1) (snoc : ∀ w : V k A, ∀ a : L k A, P (w * letter a)) : P x := by
  induction x using word_ind with
  | zero => exact zero
  | add u v h j => exact add u v h j
  | smul r i h => exact smul _ _ h
  | basis w =>
    cases w using List.reverseRecOn with
    | nil => exact empty
    | append_singleton w i =>
      have h := snoc (word w) (letter₀ k i)
      rw [letter₀,letter_single,one_smul,← word_append] at h
      exact h

theorem left_add (x y : L k A) (w : V k A) :
    left D (x+y) w = left D x w + left D y w := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]; abel
  | smul r i h => simp only [map_smul,h,smul_add]
  | empty => simp
  | cons a w => simp only [left_apply,map_add,LinearMap.add_apply,add_mul]

theorem right_add (x y : L k A) (w : V k A) :
    right D (x+y) w = right D x w + right D y w := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]; abel
  | smul r i h => simp only [map_smul,h,smul_add]
  | empty => simp
  | snoc w a => simp only [right_apply,map_add,mul_add]

theorem left_smul (r : k) (x : L k A) (w : V k A) :
    left D (r • x) w = r • left D x w := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,h,j,smul_add]
  | smul r i h => rw [map_smul,h,map_smul,smul_comm]
  | empty => simp
  | cons a w => simp only [left_apply,map_smul,LinearMap.smul_apply,smul_mul_assoc]

theorem right_smul (r : k) (x : L k A) (w : V k A) :
    right D (r • x) w = r • right D x w := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,h,j,smul_add]
  | smul r i h => rw [map_smul,h,map_smul,smul_comm]
  | empty => simp
  | snoc w a => simp only [right_apply,map_smul,mul_smul_comm]

@[simp] theorem left_zero (w : V k A) : left D 0 w = 0 := by
  simpa only [zero_smul] using left_smul D (0:k) 0 w
@[simp] theorem right_zero (w : V k A) : right D 0 w = 0 := by
  simpa only [zero_smul] using right_smul D (0:k) 0 w
@[simp] theorem left_neg (a : L k A) (w : V k A) : left D (-a) w = -left D a w := by
  simpa only [neg_one_smul] using left_smul D (-1:k) a w
@[simp] theorem right_neg (a : L k A) (w : V k A) : right D (-a) w = -right D a w := by
  simpa only [neg_one_smul] using right_smul D (-1:k) a w

theorem left_comp (x y : L k A) (w : V k A) :
    left D x (left D y w) = left D (D.mul x y) w := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]
  | smul r i h => simp only [map_smul,h]
  | empty => simp
  | cons a w => rw [left_apply,left_apply,left_apply,D.assoc]

theorem right_comp (x y : L k A) (w : V k A) :
    right D x (right D y w) = right D (D.mul y x) w := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]
  | smul r i h => simp only [map_smul,h]
  | empty => simp
  | snoc w a => rw [right_apply,right_apply,right_apply,D.assoc]

theorem left_right (x y : L k A) (w : V k A) :
    left D x (right D y w) = right D y (left D x w) := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,h,j]
  | smul r i h => simp only [map_smul,h]
  | empty => simp
  | cons a w =>
    rw [left_apply]
    induction w using by_last with
    | zero => simp
    | add u v h j => simp only [mul_add,map_add,h,j]
    | smul r i h => simp only [mul_smul_comm,map_smul,h]
    | empty =>
      rw [mul_one,mul_one,← one_mul (letter a),right_apply,one_mul,← mul_one (letter _),
        left_apply,mul_one,← one_mul (letter (D.mul x a)),right_apply,one_mul,D.assoc]
    | snoc w b =>
      rw [← mul_assoc,right_apply,mul_assoc,left_apply,← mul_assoc,← mul_assoc,right_apply]

#print axioms left_right
end HigherReconstruction.Characteristic.DiagonalBar
