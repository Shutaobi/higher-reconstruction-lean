import HigherReconstruction.XZBarExact

/-!
# Finite cut calculus for the deconcatenation diagonal

A boundary at the end of a prefix coincides with the corresponding
boundary at the start of the suffix in the adjacent cut.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

abbrev Weight (k : Type u) := List ℤ → List ℤ → k
def sumAt (φ : Weight k) (w : List ℤ) : k :=
  linearCombination k (fun t : List ℤ × List ℤ => φ t.1 t.2) (cuts w)

theorem sum_nil (φ : Weight k) : sumAt φ [] = φ [] [] := by
  simp [sumAt,cuts,tensorCell]
theorem sum_head (φ : Weight k) (a : ℤ) (w : List ℤ) :
    sumAt φ (a::w) = φ [] (a::w) + sumAt (fun x y => φ (a::x) y) w := by
  simp only [sumAt,cuts,map_add,tensorCell,linearCombination_single,one_smul]
  congr 1
  generalize cuts (k := k) w = z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single uv c => simp [push]

theorem sum_tail (φ : Weight k) (a : ℤ) (w : List ℤ) :
    sumAt φ (w++[a]) = φ (w++[a]) [] + sumAt (fun x y => φ x (y++[a])) w := by
  induction w generalizing φ with
  | nil => simp only [List.nil_append,sum_head,sum_nil];rw [add_comm]
  | cons b w ih =>
    rw [List.cons_append,sum_head,ih,sum_head,List.cons_append];abel

theorem sum_ext (w : List ℤ) {φ ψ : Weight k}
    (he : ∀ x y, x++y=w → φ x y = ψ x y) : sumAt φ w = sumAt ψ w := by
  induction w generalizing φ ψ with
  | nil => rw [sum_nil,sum_nil,he _ _ rfl]
  | cons a w ih =>
    rw [sum_head,sum_head,he _ _ rfl]
    congr 1;apply ih; intro x y h;exact he _ _ (by simp [h])

theorem sum_add (w : List ℤ) (φ ψ : Weight k) :
    sumAt (fun x y => φ x y+ψ x y) w = sumAt φ w + sumAt ψ w := by
  induction w generalizing φ ψ with
  | nil => simp [sum_nil]
  | cons a w ih => rw [sum_head,sum_head φ,sum_head ψ,ih];abel
theorem sum_sub (w : List ℤ) (φ ψ : Weight k) :
    sumAt (fun x y => φ x y-ψ x y) w = sumAt φ w - sumAt ψ w := by
  induction w generalizing φ ψ with
  | nil => simp [sum_nil]
  | cons a w ih => rw [sum_head,sum_head φ,sum_head ψ,ih];abel
theorem sum_mul (w : List ℤ) (a : k) (φ : Weight k) :
    sumAt (fun x y => a*φ x y) w = a*sumAt φ w := by
  induction w generalizing φ with
  | nil => simp [sum_nil]
  | cons b w ih => rw [sum_head,sum_head φ,ih,mul_add]
theorem sum_vanish (w : List ℤ) (φ : Weight k) (he : ∀ x y, x++y=w → φ x y=0) :
    sumAt φ w = 0 := by
  rw [sum_ext w (ψ := fun _ _ => 0) he]
  clear he φ
  induction w with
  | nil => rw [sum_nil]
  | cons a w ih => rw [sum_head,ih,add_zero]

theorem telescope (φ ψ : Weight k)
    (he : ∀ x a y, φ (x++[a]) y = ψ x (a::y)) (w : List ℤ) :
    sumAt φ w - φ [] w = sumAt ψ w - ψ w [] := by
  induction w generalizing φ ψ with
  | nil => rw [sum_nil,sum_nil,sub_self,sub_self]
  | cons a w ih =>
    have h := ih (fun x y => φ (a::x) y) (fun x y => ψ (a::x) y)
      (fun x b y => he (a::x) b y)
    rw [sum_head,sum_head ψ]
    have h' : φ [a] w = ψ [] (a::w) := he [] a w
    dsimp only at h
    rw [h'] at h
    rw [← sub_eq_zero] at h ⊢
    convert h using 1;abel

theorem deg_append (x y : List ℤ) : deg (x++y) = deg x + deg y := by simp [deg]
theorem deg_tail (w : List ℤ) (a : ℤ) : deg (w++[a]) = deg w+(a-1) := by simp [deg]

def pureWeight (f g : Functional k) (x y : List ℤ) : k :=
  mu k (deg x) (deg y) * f (atom x) * g (atom y)

theorem cup_sum (f g : Functional k) (w : List ℤ) :
    barCup f g (atom w) = sumAt (pureWeight f g) w := by
  simp only [barCup,LinearMap.comp_apply,diag_atom,pairWord,sumAt]
  congr 2
  funext t
  simp [pureWeight,mu,gradedMul]

theorem cup_normal {f g : Functional k} (hf : Normalized f) (hg : Normalized g) :
    Normalized (barCup f g) := by
  intro w hw;rw [cup_sum];apply sum_vanish
  intro x y h;subst w
  rcases List.mem_append.mp hw with hx|hy
  · rw [pureWeight,hf _ hx,mul_zero,zero_mul]
  · rw [pureWeight,hg _ hy,mul_zero]

#print axioms telescope
#print axioms cup_normal
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
