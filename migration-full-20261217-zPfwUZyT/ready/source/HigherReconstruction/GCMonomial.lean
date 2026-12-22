import HigherReconstruction.GCArrow

/-!
# Compatibility of the marked derivative with the manuscript’s cyclic cuts on monomials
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

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

def mono (k : Type u) [Field k] (w : List J) : Free k J :=
  (⟨put w.length (word k w),put_graded (word_mem _ _ (weightLength w))⟩ : Formal k J)

omit [Fintype J] in
theorem mono_eval (k : Type u) [Field k] (w t : List J) :
    c k t (mono k w) = if t=w then 1 else 0 := read_single w t

omit [Fintype J] in
theorem mono_mul (k : Type u) [Field k] (v w : List J) :
    mono k v * mono k w = mono k (v++w) := by
  apply Subtype.ext
  change times (put v.length (word k v)) (put w.length (word k w)) =
    put (v++w).length (word k (v++w))
  rw [times_put,cat_word,List.length_append]

theorem mono_letter (k : Type u) [Field k] (a : J) : mono k [a] = letter k a := by
  apply free_ext
  intro w
  rw [mono_eval,c_letter]

theorem mono_cons (k : Type u) [Field k] (a : J) (w : List J) :
    mono k (a::w) = letter k a * mono k w := by rw [←mono_letter,mono_mul];rfl

theorem D_mono (k : Type u) [Field k] (i : J) (v w : List J) :
    (asFormal (D i (mono k v) (mono k w))).val =
      put (v.length+w.length-1) (cuts k i v w) := by
  induction v generalizing w with
  | nil =>
    rw [show mono k ([]:List J) = 1 from rfl,D_one,cuts]
    change (0 : Series k J) = _
    simp [put]
  | cons a v ih =>
    rw [mono_cons,D_prepend,←mono_letter k a,mono_mul,mono_mul,cuts,put_add]
    change (asFormal (if i=a then mono k (v++w) else 0)).val +
      (asFormal (D i (mono k v) (mono k (w++[a])))).val = _
    rw [ih]
    have hn : (a::v).length+w.length-1 = (v++w).length := by simp
    have hm : v.length+(w++[a]).length-1 = (v++w).length := by simp
    rw [hn,hm]
    by_cases h : i=a
    · rw [if_pos h,if_pos h];rfl
    · rw [if_neg h,if_neg h]
      change (0 : Series k J) + _ = put _ 0 + _
      simp [put]

theorem cyclic_mono (k : Type u) [Field k] (i : J) (v : List J) :
    (asFormal (D i (mono k v) 1)).val = dCyc (order J) i (asFormal (mono k v)).val := by
  change (asFormal (D i (mono k v) (mono k []))).val =
    dCyc (order J) i (put v.length (word k v))
  rw [D_mono]
  funext n
  change put _ _ n = deriv k i (put v.length (word k v) (n+1))
  rw [put_at,put_at]
  cases v with
  | nil => simp [cuts]
  | cons a v =>
    simp only [List.length_cons,List.length_nil,add_zero,Nat.add_sub_cancel,Nat.succ.injEq]
    split <;> simp

#print axioms cyclic_mono
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
