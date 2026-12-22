import HigherReconstruction.KYDiff
import HigherReconstruction.KYMoment

/-!
# The time-loop differential on the word presentation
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

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

open HigherReconstruction.CompletedGinzburg

omit [Fintype J] in
theorem read_double_word (k : Type u) [Field k] (w : List (J ⊕ J)) (v : List (Tag J)) :
    read double (word k w) v = c k v (mono k (w.map double)) := by
  rw [mono_eval]
  by_cases h : v=w.map double
  · subst v
    rw [read_map (tag:=double (I:=Vtx.{u}) (J:=J)) (fun _ _ e => Sum.inl.inj e),if_pos rfl]
    exact Finsupp.single_eq_same
  · rw [if_neg h]
    unfold read
    split
    · next h' =>
      exact Finsupp.single_eq_of_ne (fun e => h (h'.choose_spec.symm.trans (congrArg _ e)))
    · rfl

theorem read_term (k : Type u) [Field k] (a : J) (v : List (Tag J)) :
    read double (momentTerm (bouquet J) k PUnit.unit a) v =
    c k v (bracket (ori k a) (rev k a)) := by
  rw [bracket,ori,rev,←mono_letter,←mono_letter,mono_mul,mono_mul,map_sub]
  have he : read double (momentTerm (bouquet J) k PUnit.unit a) v =
      read double (word k [Sum.inl a, Sum.inr a]) v -
      read double (word k [Sum.inr a, Sum.inl a]) v := by
    rw [momentTerm,if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _)]
    unfold read
    split
    · rfl
    · rw [sub_zero]
  rw [he,read_double_word,read_double_word]
  rfl

theorem unpack_commutators (k J : Type u) [Field k] [Fintype J] :
    unpack k J (commutators k J) = GZ.bracket (bouquet J) k Finset.univ PUnit.unit := by
  funext p
  rw [unpack_apply,commutators,map_sum,GZ.bracket,if_pos (Subsingleton.elim _ _)]
  simp only [←read_term,moment]
  unfold read
  split
  · rw [Finsupp.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [momentTerm]
  · rw [Finset.sum_const_zero]

variable {W : Series k J} (G : Gamma (bouquet J) W)

theorem diff_clock : differential G (clock k J) = commutators k J := by
  apply (unpack k J).injective
  rw [unpack_diff,clock,unpack_letter,unpack_commutators]
  exact G.d_time PUnit.unit

#print axioms diff_clock
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
