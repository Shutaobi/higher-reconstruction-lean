import HigherReconstruction.DiagonalStrictPower

/-! # Internal differentials do not raise word length; binary operations lower it -/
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

theorem filtered_of_words {b : V k A →ₗ[k] V k B}
    (e : ∀ w, b (word w) ∈ Short k B (w.length+1)) : Filtered b := by
  intro n x hx
  apply map_mem_of_single
  intro i hi
  have d : (FreeMonoid.toList i).length < n := mem_short.mp hx i hi
  exact short_mono d (e _)

theorem cons_short (x : L k A) {w : V k A} (h : w ∈ Short k A n) :
    letter x*w ∈ Short k A (n+1) := by
  cases n with
  | zero => rw [short_zero h,mul_zero];exact Submodule.zero_mem _
  | succ n =>
    rw [show n.succ+1=1+n+1 by omega]
    exact mul_short 1 n (letter_short x) h

theorem filtered_left (D : RawDG k g) (x : L k A) : Filtered (left D x) := by
  apply filtered_of_words
  intro w
  cases w with
  | nil => rw [word_nil,left_one];exact Submodule.zero_mem _
  | cons i w =>
    rw [cons,left_apply,List.length_cons]
    exact cons_short _ (word_short w (by omega))

theorem filtered_bar (D : RawDG k g) : Filtered D.b := by
  apply filtered_of_words
  intro w
  induction w with
  | nil => rw [word_nil,D.b_zero];exact Submodule.zero_mem _
  | cons i w ih =>
    rw [cons,b_first,List.length_cons]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_) ?_
    · exact cons_short _ (word_short w (by omega))
    · exact short_mono (Nat.le_succ (w.length+1))
        (filtered_left D _ (word_short w (Nat.lt_succ_self _)))
    · exact cons_short _ ih

#print axioms filtered_left
#print axioms filtered_bar
end StrictDG
end HigherReconstruction.Characteristic
end
