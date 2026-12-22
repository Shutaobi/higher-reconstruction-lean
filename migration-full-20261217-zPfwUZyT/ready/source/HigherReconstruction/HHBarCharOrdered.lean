import HigherReconstruction.HHBarCharPathAdapter

/-!
Ordered double insertion of two strict elements. The first element
x has suspended degree 0; the second y has suspended degree s.
Exactly one ordering is used, so the adjacent face is the product xy
and not their commutator.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {r : ℤ}
variable (g : A → ℤ) (x y : L k A) (s : ℤ)
set_option maxHeartbeats 950000


def gaps₂ : List A → V k A
  | [] => letter x * letter y
  | a::w => letter x * put g s y (word (a::w)) +
    koszulSign k (s*g a) • (word [a] * gaps₂ w)

def pair : Op k A := Finsupp.linearCombination k (fun i => gaps₂ g x y s (FreeMonoid.toList i))

theorem pair_word (w : List A) : pair g x y s (word w) = gaps₂ g x y s w := by
  let f := fun i => gaps₂ g x y s (FreeMonoid.toList i)
  exact (Finsupp.linearCombination_single (v:=f) k 1 (FreeMonoid.ofList w)).trans (one_smul _ _)

theorem pair_one : pair g x y s 1 = letter x * letter y := by
  rw [← word_nil,pair_word,gaps₂]

theorem pair_cons (a : A) (w : List A) :
    pair g x y s (word (a::w)) = letter x * put g s y (word (a::w)) +
      koszulSign k (s*g a) • (word [a] * pair g x y s (word w)) := by
  rw [pair_word,pair_word,gaps₂]

theorem pair_prepend (a : A) (v : V k A) :
    pair g x y s (word [a] * v) = letter x * put g s y (word [a] * v) +
      koszulSign k (s*g a) • (word [a] * pair g x y s v) := by
  have e : (pair g x y s).comp (LinearMap.mul k _ (word [a])) =
      (LinearMap.mul k _ (letter x)).comp ((put g s y).comp (LinearMap.mul k _ (word [a]))) +
      koszulSign k (s*g a) • (LinearMap.mul k _ (word [a])).comp (pair g x y s) := by
    apply ext_word
    intro w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.mul_apply',← word_append]
    exact pair_cons g x y s a w
  exact LinearMap.congr_fun e v

theorem pair_grade (hx : Grade g 0 x) (hy : Grade g s y) (w : List A) :
    pair g x y s (word w) ∈ Homogeneous k g (degree g w+s) := by
  induction w with
  | nil =>
    rw [word_nil,pair_one,show degree g []=0 by simp [degree]]
    exact grade_mul (letter_grade hx) (letter_grade hy)
  | cons a w h =>
    rw [pair_cons]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · simpa only [zero_add] using grade_mul (letter_grade hx) ((put_form g s y (letter_grade hy)).1 (a::w))
    · rw [show degree g (a::w)+s=degree g [a]+(degree g w+s) by simp [degree,add_assoc]]
      exact grade_mul (word_grade _ _) h

theorem pair_min (w : List A) : pair g x y s (word w) ∈ AtLeast k A (w.length+2) := by
  induction w with
  | nil => rw [word_nil,pair_one]; have h := atLeast_mul (atLeast_letter x) (atLeast_letter y); exact h
  | cons a w h =>
    rw [pair_cons]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · rw [show (a::w).length+2=1+((a::w).length+1) by omega]
      exact atLeast_mul (atLeast_letter _) (put_min _ _ _ _)
    · rw [show (a::w).length+2=1+(w.length+2) by simp;omega]
      exact atLeast_mul (supported_word (w:=[a]) le_rfl) h

theorem pair_core : corestrict.comp (pair g x y s) = 0 := by
  apply ext_word
  intro w
  exact corestrict_atLeast_two (atLeast_mono (pair_min g x y s w) (by omega))

#print axioms pair_grade
#print axioms pair_core
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
