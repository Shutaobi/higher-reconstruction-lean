import HigherReconstruction.DiagonalStrictSplitting
import HigherReconstruction.DiagonalStrictFiltered

/-! # Tensor homotopy with the actual prefix signs -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)
namespace Splitting
variable {f : StrictDG D E} (S : Splitting f)

def tensor : List B → V k B
  | [] => 0
  | i::w => letter (S.K (letter₀ k i))*word w -
    letter (S.Q (θ h 1 (letter₀ k i)))*tensor w

def H : Op k B := onWord S.tensor

theorem empty : S.H 1 = 0 := by rw [H,← word_nil,on_word,tensor]

theorem head (a : L k B) (w : V k B) :
    S.H (letter a * w) =
      letter (S.K a)*w - letter (S.Q (θ h 1 a))*S.H w := by
  induction a using letter_ind with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,add_mul,ha,hb]
    abel
  | smul c i ih => simp only [map_smul,smul_mul_assoc,ih,smul_sub]
  | basis i =>
    induction w using word_ind with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add,mul_add,hu,hv]
      abel
    | smul c i ih => simp only [map_smul,mul_smul_comm,ih,smul_sub]
    | basis w =>
      rw [← cons,H,on_word,on_word,tensor]

theorem only (x : L k B) : S.H (letter x) = letter (S.K x) := by
  simpa only [mul_one,S.empty,mul_zero,sub_zero] using S.head x 1

theorem annihilate (x : V k A) : S.H (diagonal f.f x) = 0 := by
  induction x using word_ind with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | smul c i ih => rw [map_smul,map_smul,ih,smul_zero]
  | basis w =>
    induction w with
    | nil => rw [word_nil,map_one,S.empty]
    | cons i w ih =>
      rw [cons,map_mul,diagonal_letter,S.head,S.vanish,map_zero,zero_mul,ih,mul_zero,sub_zero]

theorem no_empty (x : V k B) : counit k B (S.H x) = 0 := by
  induction x using by_first with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | smul c i ih => rw [map_smul,map_smul,ih,smul_zero]
  | empty => rw [S.empty,map_zero]
  | cons a w => rw [S.head,map_sub,map_mul,map_mul,counit_letter,counit_letter,zero_mul,zero_mul,sub_zero]

theorem core (x : V k B) : corestrict (S.H x) = S.K (corestrict x) := by
  induction x using by_first with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | empty => rw [S.empty,map_zero,← word_nil,corestrict_word];simp
  | cons a w =>
    rw [S.head,map_sub,core_first,core_first,core_first,S.no_empty,zero_smul,sub_zero,map_smul]

#print axioms head
#print axioms annihilate
#print axioms core
end Splitting
end StrictDG
end HigherReconstruction.Characteristic
end
