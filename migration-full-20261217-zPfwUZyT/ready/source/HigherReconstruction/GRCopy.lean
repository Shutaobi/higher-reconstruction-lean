import HigherReconstruction.GZTheorem

/-!
# Polynomial reindexing and cyclic partials along an injection
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')

def copy (k : Type u) [Field k] (j : J' → J) : Poly k J' →ₗ[k] Poly k J :=
  Finsupp.linearCombination k (fun w => word k (w.map j))

theorem copy_word (j : J' → J) (w : List J') :
    copy k j (word k w) = word k (w.map j) := by simp [copy,word]

theorem copy_value {j : J' → J} (hj : Function.Injective j)
    (f : Poly k J') (w : List J') : copy k j f (w.map j) = f w := by
  induction f using word_ind with
  | one u =>
    rw [copy_word]
    by_cases h : u=w
    · subst w;simp [word]
    · rw [word,word,Finsupp.single_eq_of_ne
        (show w.map j ≠ u.map j from fun e => h (((List.map_injective_iff.mpr hj) e).symm)),
        Finsupp.single_eq_of_ne (Ne.symm h)]
  | zero => simp
  | add _ _ hf hg => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hf,hg]
  | smul _ _ hf => rw [map_smul,Finsupp.smul_apply,Finsupp.smul_apply,hf]

theorem copy_injective {j : J' → J} (hj : Function.Injective j) :
    Function.Injective (copy k j) := by
  intro f g he
  apply Finsupp.ext
  intro w
  rw [← copy_value hj f w,he,copy_value hj]

theorem copy_cuts [DecidableEq J'] [DecidableEq J] {j : J' → J} (hj : Function.Injective j)
    (a : J') (w l : List J') :
    copy k j (cuts k a w l) = cuts k (j a) (w.map j) (l.map j) := by
  induction w generalizing l with
  | nil => simp [cuts]
  | cons x w ih =>
    simp only [cuts,List.map_cons,hj.eq_iff,map_add,ih,List.map_append,List.map_nil]
    by_cases h : a=x <;> simp [h,copy_word]

theorem copy_deriv [DecidableEq J'] [DecidableEq J] {j : J' → J} (hj : Function.Injective j)
    (a : J') (f : Poly k J') : copy k j (deriv k a f) = deriv k (j a) (copy k j f) := by
  induction f using word_ind with
  | one u => rw [copy_word,deriv_word,deriv_word,copy_cuts hj];rfl
  | zero => simp
  | add _ _ hf hg => simp only [map_add,hf,hg]
  | smul _ _ hf => simp only [map_smul,hf]

#print axioms copy_injective
#print axioms copy_deriv
end HigherReconstruction.PCDual.GZ
