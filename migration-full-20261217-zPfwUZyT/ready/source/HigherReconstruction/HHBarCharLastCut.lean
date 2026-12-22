import HigherReconstruction.HHBarCharEdgeCut

/-! The last face and the shared junction term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

theorem left_last (a b : L k A) (w : V k A) :
    left D a (w * letter b) = left D a w * letter b + counit k A w • letter (D.mul a b) := by
  induction w using by_first with
  | zero => simp
  | add u v h j =>
    simp only [add_mul,map_add,add_smul,h,j]
    abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_add,smul_eq_mul,mul_smul]
  | empty => rw [one_mul,← mul_one (letter b),left_apply, left_one,zero_mul,map_one,one_smul,zero_add,mul_one]
  | cons x v => rw [mul_assoc,left_apply,left_apply,mul_assoc,map_mul,counit_letter,zero_mul,zero_smul,add_zero]

theorem right_first (a b : L k A) (w : V k A) :
    right D b (letter a * w) = letter a * right D b w + counit k A w • letter (D.mul a b) := by
  induction w using by_last with
  | zero => simp
  | add u v h j =>
    simp only [mul_add,map_add,add_smul,h,j]
    abel
  | smul r i h => simp only [map_smul,mul_smul_comm,h,smul_add,smul_eq_mul,mul_smul]
  | empty => rw [mul_one,← one_mul (letter a),right_apply,right_one,mul_zero,map_one,one_smul,zero_add,one_mul]
  | snoc v x =>
    rw [← mul_assoc,right_apply,right_apply,mul_assoc,map_mul,counit_letter,mul_zero,zero_smul,add_zero]

theorem parity_first (g : A → ℤ) (a : L k A) (w : V k A) :
    parity g (letter a * w) = -(letter (θ g 1 a) * parity g w) := by
  induction a using letter_ind with
  | zero => simp
  | add x y h j => simp only [map_add,add_mul,h,j,neg_add]
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_neg]
  | basis i =>
    have e := sign_prepend g 1 i w (k:=k)
    simp only [signOp,one_mul] at e
    rw [theta_grade 1 (atom_grade g i),one_mul,← neg_sign,neg_smul,map_neg,map_smul,
      letter₀,letter_single,one_smul,e,neg_mul,neg_neg,smul_mul_assoc]

theorem b_last (w : V k A) (a : L k A) :
    D.b (w * letter a) = D.b w * letter a - parity g w * letter (D.d a)
      + right D a (parity g w) := by
  induction w using word_ind with
  | zero => simp
  | add u v h j =>
    simp only [map_add,add_mul,h,j]
    abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_sub,smul_add]
  | basis w =>
    induction w with
    | nil =>
      rw [word_nil,one_mul,D.b_zero,parity_one,zero_mul,right_one,one_mul,add_zero,
        ← mul_one (letter a),b_first,left_one,D.b_zero,mul_zero,mul_one,sub_zero,sub_zero,zero_sub]
    | cons i w e =>
      rw [show word (k:=k) (i::w) = letter (letter₀ k i) * word w by
        rw [letter₀,letter_single,one_smul,← word_append]; rfl]
      have eps : counit k A (parity g (word w)) = counit k A (word w) :=
        LinearMap.congr_fun (parity_counital g) _
      rw [mul_assoc,b_first,b_first,parity_first,e,left_last,map_neg,right_first,eps]
      simp only [sub_mul,mul_sub,neg_mul,mul_add,mul_assoc]
      abel

#print axioms b_last
end HigherReconstruction.Characteristic.DiagonalBar
