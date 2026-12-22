import HigherReconstruction.GXRadical

/-!
# First-letter splitting in a completed free algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

theorem c_mul (x y : Free k J) (w : List J) :
    c k w (x*y) = sumCuts (fun l t => c k l x * c k t y) w :=
  convolution_value (asFormal x).property (asFormal y).property w

variable [Fintype J]

def letter (k : Type u) [Field k] (a : J) : Free k J :=
  fromList (fun w => if w=[a] then 1 else 0)

theorem c_letter (a : J) (w : List J) :
    c k w (letter k a) = if w=[a] then 1 else 0 := fromList_eval _ _

theorem letter_order (k : Type u) [Field k] (a : J) : Van 1 (letter k a) := by
  intro w hw
  rw [c_letter,if_neg]
  intro he
  subst w
  simp at hw

theorem letter_mul (a b : J) (x : Free k J) (w : List J) :
    c k (b::w) (letter k a*x) = if b=a then c k w x else 0 := by
  rw [c_mul,sumCuts,c_letter,if_neg (by simp),zero_mul,zero_add]
  rw [sumCuts_only_first]
  · rw [c_letter]
    by_cases h : b=a <;> simp [h]
  · intro l r hl
    rw [c_letter,if_neg,mul_eq_zero]
    · exact Or.inl rfl
    · exact fun he => hl (List.cons.inj he).2

def tail (a : J) (x : Free k J) : Free k J := fromList (fun w => c k (a::w) x)

theorem tail_read (a : J) (x : Free k J) (w : List J) :
    c k w (tail a x) = c k (a::w) x := fromList_eval _ _

theorem tail_van {n : ℕ} {x : Free k J} (hx : Van (n+1) x) (a : J) : Van n (tail a x) := by
  intro w hw
  rw [tail_read]
  exact hx _ (by simp [hw])

theorem decompose {x : Free k J} (hx : Van 1 x) : x = ∑ a : J, letter k a * tail a x := by
  apply free_ext
  intro w
  rw [map_sum]
  cases w with
  | nil =>
    rw [hx [] (by simp)]
    exact (Finset.sum_eq_zero fun a _ => ((letter_order k a).mul_r (tail a x)) [] (by simp)).symm
  | cons b w =>
    simp only [letter_mul,tail_read]
    simp

#print axioms decompose
end HigherReconstruction.PCDual.GZ.Jacobi
