import HigherReconstruction.DiagonalVectorSymbol

/-! # A derivation corrected by a zero-ary term is a cocycle -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
    {D : RawDG k g}
namespace Corrected
variable (a : L k A →ₗ[k] L k A)

structure Data (D : RawDG k g) where
  a : L k A →ₗ[k] L k A
  y : L k A
  grades : Preserves g a
  odd : Grade g 0 y
  closed : D.d y = 0
  product : ∀ x z, a (D.mul x z) = D.mul (a x) z + D.mul x (a z)
  inner : ∀ i, a (D.d (letter₀ k i)) - D.d (a (letter₀ k i)) =
    D.mul y (letter₀ k i) - koszulSign k (g i + 1) • D.mul (letter₀ k i) y

namespace Data
variable (P : Data D)

def op := unary g P.a - put g 0 P.y

theorem form : Form g 0 P.op :=
  (unary_form P.a P.grades).sub (put_form _ _ _ (letter_grade P.odd))

theorem closed_loop : D.bar.diff 0 P.op = 0 := by
  apply (D.bar.diff_form P.form).2.detect rfl (signOp_one _ _)
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.zero_apply,op,map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero]
  match w with
  | [] =>
    rw [unary_symbol,DG.constant_symbol,word_nil,unary_zero,map_zero,RawDG.m,map_zero,sub_zero,
      put_one,D.presentation.on_one]
    change 0 = - D.d P.y
    rw [P.closed,neg_zero]
  | [i] =>
    rw [unary_symbol,unary_one,D.project_letter,RawDG.m,map_neg,sub_neg_eq_add,add_comm,
      ← sub_eq_add_neg,P.inner,D.presentation.symbol_single 0 _ P.odd,
      sign_zero,one_smul,zero_add,one_mul]
    rfl
  | i::j::w =>
    have z := DG.constant_symbol (B:=D.bar) 0 P.y (i::j::w)
    rw [z]
    have e : corestrict (D.bar.b (put g 0 P.y (word (i::j::w)))) = 0 :=
      D.project_long (atLeast_mono (put_min g 0 P.y (i::j::w)) (by simp))
    rw [e]
    cases w with
    | nil => exact unary_product P.a D P.grades P.product i j
    | cons l w =>
      rw [unary_symbol,unary_long _ _ _ _ (by simp),D.higher _ (by simp),map_zero,sub_zero]

def cycle : D.bar.cycles 0 := ⟨P.op,P.form,P.closed_loop⟩

#print axioms closed_loop
#print axioms cycle
end Data
end Corrected
end HigherReconstruction.Characteristic
end
