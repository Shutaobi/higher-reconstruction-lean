import HigherReconstruction.HHBarCharEmpty
import Mathlib.Data.Nat.Factorial.Basic

/-!
# §2.4, lines 813–824: the gap formula in every arity

The suspended twisting letter has degree zero. Each tensor receives
all ways of inserting n labelled copies in its gaps, with repetition
allowed in a gap. Forgetting the order of insertion costs n!, even when
different gap placements happen to produce the same underlying word.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


variable (g : A → ℤ) (x : Letters k A)

/-- Coefficient of the n-fold brace: choose the leftmost output,
either a new copy of x or the first original letter. -/
def gaps : ℕ → List A → Words k A
  | 0, w => word w
  | n+1, [] => letter x * gaps n []
  | n+1, a::w => letter x * gaps n (a::w) + word [a] * gaps (n+1) w

theorem gaps_empty (n : ℕ) : gaps x n [] = (letter x)^n := by
  induction n with
  | zero => rw [gaps,word_nil,pow_zero]
  | succ n h => rw [gaps,h,pow_succ']

theorem put_even (a : A) (v : Words k A) :
    put g 0 x (word [a]*v) = letter x * (word [a]*v) + word [a] * put g 0 x v := by
  rw [put_prepend,zero_mul,sign_zero,one_smul]

theorem put_letter_mul (y : Letters k A) (v : Words k A) :
    put g 0 x (letter y*v) = letter x * (letter y*v) + letter y * put g 0 x v := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b h l =>
    rw [map_add,add_mul,map_add,h,l,mul_add,add_mul]
    abel
  | single a r =>
    rw [letter_single,smul_mul_assoc,map_smul,put_even,smul_add,
      mul_smul_comm,smul_mul_assoc]

theorem gaps_one (w : List A) : gaps x 1 w = put g 0 x (word w) := by
  induction w with
  | nil => rw [gaps_empty,pow_one,word_nil,put_one]
  | cons a w h => rw [gaps,gaps,h,put_cons,zero_mul,sign_zero,one_smul]

theorem put_gaps (n : ℕ) (w : List A) :
    put g 0 x (gaps x n w) = ((n:k)+1) • gaps x (n+1) w := by
  induction n generalizing w with
  | zero => rw [gaps,gaps_one g,Nat.cast_zero,zero_add,one_smul]
  | succ n h =>
    induction w with
    | nil =>
      have e : put g 0 x (gaps x (n+1) []) =
          letter x * gaps x (n+1) [] + letter x * put g 0 x (gaps x n []) := by
        rw [gaps,put_letter_mul]
      rw [e,h,mul_smul_comm,Nat.cast_succ,add_smul ((n:k)+1) 1,one_smul,
        show gaps x (n+1+1) [] = letter x * gaps x (n+1) [] by rw [gaps]]
      abel
    | cons a w hw =>
      have e : put g 0 x (gaps x (n+1) (a::w)) =
          letter x * gaps x (n+1) (a::w) +
          letter x * put g 0 x (gaps x n (a::w)) + word [a] * put g 0 x (gaps x (n+1) w) := by
        rw [gaps,map_add,put_letter_mul,put_even,mul_add]; abel
      rw [e,h,hw,mul_smul_comm,mul_smul_comm,
        show gaps x (n+1+1) (a::w) =
          letter x * gaps x (n+1) (a::w) + word [a] * gaps x (n+1+1) w by rw [gaps],
        smul_add,Nat.cast_succ,add_smul ((n:k)+1) 1 (letter x * _),one_smul]
      abel

theorem put_iterate (n : ℕ) (w : List A) :
    (⇑(put g 0 x))^[n] (word w) = (n.factorial : k) • gaps x n w := by
  induction n with
  | zero => simp [gaps]
  | succ n h =>
    rw [Function.iterate_succ_apply',h,map_smul,put_gaps,smul_smul,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ,mul_comm]

#print axioms put_gaps
#print axioms put_iterate
end HigherReconstruction.Characteristic
