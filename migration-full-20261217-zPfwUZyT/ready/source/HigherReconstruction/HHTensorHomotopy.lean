import HigherReconstruction.HHFieldSplit
import HigherReconstruction.HHArityUnary

/-!
# The unary tensor comparison, including signs

The graded homotopy on tensor powers need not be assumed, nor does one need
a finite-dimensional dual. For r and h obtained by field splitting, set j=i r.
The operator on a word sums the terms with j on every preceding letter, h
on the distinguished letter, identity on following letters, with the Koszul
sign of the prefix. Its commutator with unary insertion telescopes.
-/
namespace HigherReconstruction.HHArityCone.Word
open BarTriangular BarCoderivation BarMarked BarVariation BarDesuspension HHBarMap
noncomputable section

variable {k A B : Type*} [Field k]

theorem parity_single (g : A → ℤ) (a : A) :
    parityLetter g (Finsupp.single a (1:k)) = koszulSign k (g a) • Finsupp.single a 1 :=
  parityLetter_grade g (g a) _ fun b hb => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    rfl

theorem diag_cons (t : Letters k A →ₗ[k] Letters k B) (a : A) (w : List A) :
    diagonal t (word (a::w)) =
      letter (t (Finsupp.single a 1)) * diagonal t (word w) := by
  rw [diagonal_word, diagonal_word]
  rfl

def tensorAux (g : A → ℤ) (h j : Letters k A →ₗ[k] Letters k A) : List A → Words k A
  | [] => 0
  | a::w => letter (h (Finsupp.single a 1)) * word w +
      koszulSign k (g a) • (letter (j (Finsupp.single a 1)) * tensorAux g h j w)

def tensor (g : A → ℤ) (h j : Letters k A →ₗ[k] Letters k A) :
    Words k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k (fun w => tensorAux g h j (FreeMonoid.toList w))

theorem tensor_word (g : A → ℤ) (h j : Letters k A →ₗ[k] Letters k A) (w : List A) :
    tensor g h j (word w) = tensorAux g h j w := by
  change Finsupp.linearCombination k _ (Finsupp.single (FreeMonoid.ofList w) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

theorem tensor_nil (g : A → ℤ) (h j : Letters k A →ₗ[k] Letters k A) :
    tensor g h j (word []) = 0 := tensor_word _ _ _ _

theorem tensor_cons (g : A → ℤ) (h j : Letters k A →ₗ[k] Letters k A) (a : A) (w : List A) :
    tensor g h j (word (a::w)) = letter (h (Finsupp.single a 1)) * word w +
      koszulSign k (g a) • (letter (j (Finsupp.single a 1)) * tensor g h j (word w)) := by
  rw [tensor_word, tensor_word, tensorAux]

theorem tensor_letter_mul (g : A → ℤ) (h j : Letters k A →ₗ[k] Letters k A)
    (x : Letters k A) (w : Words k A) :
    tensor g h j (letter x * w) = letter (h x) * w +
      letter (j (parityLetter g x)) * tensor g h j w := by
  let T := tensor g h j
  have e (a : A) : T.comp (LinearMap.mulLeft k (word [a])) =
      LinearMap.mulLeft k (letter (h (Finsupp.single a 1))) +
      koszulSign k (g a) • ((LinearMap.mulLeft k (letter (j (Finsupp.single a 1)))).comp T) := by
    apply ext_word
    intro z
    change T (word [a] * word z) = letter (h (Finsupp.single a 1)) * word z +
      koszulSign k (g a) • (letter (j (Finsupp.single a 1)) * T (word z))
    rw [← word_append]
    exact tensor_cons _ _ _ _ _
  have e' : T.comp ((LinearMap.mulRight k w).comp letter) =
      (LinearMap.mulRight k w).comp (letter.comp h) +
      (LinearMap.mulRight k (T w)).comp (letter.comp (j.comp (parityLetter g))) := by
    apply letter_ext
    intro a
    change T (letter (Finsupp.single a 1) * w) = letter (h (Finsupp.single a 1)) * w +
      letter (j (parityLetter g (Finsupp.single a 1))) * T w
    rw [letter_single, one_smul, parity_single, map_smul, map_smul, smul_mul_assoc]
    exact LinearMap.congr_fun (e a) w
  exact LinearMap.congr_fun e' x

theorem unaryD_tensor (g : A → ℤ) (b : Letters k A →ₗ[k] Letters k A) :
    unaryD g b = tensor g b LinearMap.id := by
  apply ext_word
  intro w
  induction w with
  | nil => rw [unaryD_nil, tensor_nil]
  | cons a w ih =>
    rw [unaryD_cons, tensor_cons, LinearMap.id_apply, letter_single, one_smul, ih]

theorem unaryD_mul (g : A → ℤ) (b : Letters k A →ₗ[k] Letters k A)
    (x : Letters k A) (w : Words k A) :
    unaryD g b (letter x * w) = letter (b x) * w +
      letter (parityLetter g x) * unaryD g b w := by
  rw [unaryD_tensor, tensor_letter_mul, LinearMap.id_apply]

theorem diag_kills_unary {b : Letters k A →ₗ[k] Letters k A}
    {t : Letters k A →ₗ[k] Letters k B} (g : A → ℤ) (tb : ∀ x, t (b x) = 0) :
    (diagonal t).toLinearMap.comp (unaryD g b) = 0 := by
  apply ext_word
  intro w
  induction w with
  | nil => rw [LinearMap.comp_apply, unaryD_nil, map_zero, LinearMap.zero_apply]
  | cons a w ih =>
    change diagonal t (unaryD g b (word w)) = 0 at ih
    change diagonal t (unaryD g b (word (a::w))) = 0
    rw [unaryD_cons, map_add, map_mul, diagonal_letter, tb, map_zero, zero_mul,
      map_smul, map_mul, ih, mul_zero, smul_zero, add_zero]

theorem unaryD_zero (g : A → ℤ) : unaryD g (0 : Letters k A →ₗ[k] Letters k A) = 0 := by
  apply ext_word
  intro w
  induction w with
  | nil => exact unaryD_nil _ _
  | cons a w ih =>
    rw [unaryD_cons, ih]
    simp

variable {g : A → ℤ} {gB : B → ℤ} {i : Letters k A →ₗ[k] Letters k B}
  {b : Letters k B →ₗ[k] Letters k B}

namespace GradedRetract
variable (T : GradedRetract g gB i b)

abbrev j := i.comp T.r
abbrev H := tensor gB T.h T.j

theorem rb_zero (x : Letters k B) : T.j (b x) = 0 := by
  rw [j, LinearMap.comp_apply, T.rb, map_zero]

theorem homotopy_word (gi : Degree g gB 0 i) (gb : Degree gB gB 1 b)
    (bi : ∀ x, b (i x) = 0) (w : List B) :
    unaryD gB b (T.H (word w)) + T.H (unaryD gB b (word w)) =
      word w - diagonal T.j (word w) := by
  induction w with
  | nil =>
    change unaryD gB b (tensor gB T.h T.j (word [])) + _ = _
    rw [tensor_nil, unaryD_nil, map_zero, map_zero, add_zero, word_nil, map_one, sub_self]
  | cons a w ih =>
    let v := Finsupp.single a (1:k)
    have pj : parityLetter gB (T.j v) = koszulSign k (gB a) • T.j v := by
      exact parityLetter_grade gB _ _ (fun y hy => by simpa only [add_zero] using T.jGrade gi a y hy)
    have ph : parityLetter gB (T.h v) = -koszulSign k (gB a) • T.h v := by
      rw [parityLetter_grade gB _ _ (T.hGrade a), koszulSign_add, sign_neg_one, mul_neg_one]
    have pb : parityLetter gB (b v) = -koszulSign k (gB a) • b v := by
      rw [parityLetter_grade gB _ _ (gb a), ← neg_sign]
    have bj : b (T.j v) = 0 := bi _
    have ee : word (k:=k) [a] = letter v := by
      dsimp [v]
      rw [letter_single, one_smul]
    have e : word (k:=k) (a::w) = letter v * word w := by rw [← ee, ← word_append]; rfl
    rw [e, map_mul (diagonal T.j), diagonal_letter, unaryD_mul]
    unfold H
    rw [tensor_letter_mul, map_add, unaryD_mul, unaryD_mul, map_add, tensor_letter_mul,
      tensor_letter_mul]
    have pv : parityLetter gB v = koszulSign k (gB a) • v := parity_single _ _
    rw [ph, pb, pv]
    simp only [map_neg, neg_mul, neg_zero, map_smul, bj, T.rb_zero, map_zero, zero_mul, pj, pv,
      smul_mul_assoc, sign_smul_involutive, neg_smul, smul_zero, zero_add, add_zero]
    have first : letter (b (T.h v)) + letter (T.h (b v)) = letter v - letter (T.j v) := by
      rw [← map_add, T.dh, map_sub]; rfl
    have e1 := congrArg (fun x : Words k B => x * word w) first
    simp only [add_mul, sub_mul] at e1
    have e2 := congrArg (fun x : Words k B => letter (T.j v) * x) ih
    simp only [mul_add, mul_sub, H] at e2
    calc
      _ = (letter (b (T.h v)) * word w + letter (T.h (b v)) * word w) +
        (letter (T.j v) * unaryD gB b (tensor gB T.h T.j (word w)) +
          letter (T.j v) * tensor gB T.h T.j (unaryD gB b (word w))) := by abel
      _ = _ := by rw [e1, e2]; abel

theorem homotopy (gi : Degree g gB 0 i) (gb : Degree gB gB 1 b)
    (bi : ∀ x, b (i x) = 0) (x : Words k B) :
    unaryD gB b (T.H x) + T.H (unaryD gB b x) = x - diagonal T.j x := by
  have e : (unaryD gB b).comp T.H + T.H.comp (unaryD gB b) =
      LinearMap.id - (diagonal T.j).toLinearMap := ext_word (T.homotopy_word gi gb bi)
  exact LinearMap.congr_fun e x

end GradedRetract
end
end HigherReconstruction.HHArityCone.Word
