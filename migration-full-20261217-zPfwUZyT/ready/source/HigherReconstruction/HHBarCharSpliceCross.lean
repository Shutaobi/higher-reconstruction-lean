import HigherReconstruction.HHBarCharGaugeContract
/-! The only bar face crossing a specified seam is its adjacent
binary product. This identity includes the signs on the two tails. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
variable (D : RawDG k g)
set_option maxHeartbeats 900000

theorem seam_left (u w : V k A) (x a : L k A) :
    left D x (u * (letter a*w)) =
      left D x u * (letter a*w) + counit k A u • (letter (D.mul x a) * w) := by
  induction u using by_first with
  | zero => simp
  | add u v h j =>
    rw [add_mul,map_add,h,j,map_add,add_mul,map_add,add_smul]
    abel
  | smul r u h =>
    rw [smul_mul_assoc,map_smul,h,smul_add,map_smul,smul_mul_assoc,map_smul,smul_assoc]
  | empty => simp [left_apply]
  | cons b v => rw [mul_assoc,left_apply,left_apply,mul_assoc,map_mul,counit_letter,zero_mul,zero_smul,add_zero]

theorem cross (u w : V k A) (a : L k A) :
    D.b (u * (letter a*w)) =
      D.b u * (letter a*w) + parity g u * D.b (letter a*w) +
        right D a (parity g u) * w := by
  induction u using word_ind with
  | zero => simp
  | add u v h j => simp only [map_add,add_mul,h,j]; abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,smul_add]
  | basis s =>
    induction s with
    | nil => rw [word_nil,one_mul,D.b_zero,parity_one,zero_mul,right_one,zero_mul,one_mul,zero_add,add_zero]
    | cons i s ih =>
      rw [show word (k:=k) (i::s) = letter (letter₀ k i) * word s by
        rw [letter₀,letter_single,one_smul,← word_append]; rfl]
      have eps : counit k A (parity g (word s)) = counit k A (word s) :=
        LinearMap.congr_fun (parity_counital g) _
      rw [mul_assoc,b_first,b_first,parity_first,ih,seam_left,map_neg,right_first,eps]
      simp only [sub_mul,neg_mul,mul_add,add_mul,mul_assoc,smul_mul_assoc]
      abel

#print axioms cross
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
