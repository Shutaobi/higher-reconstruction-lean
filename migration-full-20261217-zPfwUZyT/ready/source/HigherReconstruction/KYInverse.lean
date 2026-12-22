import HigherReconstruction.KYExtend

/-!
# The inverse change of arrows cancels the reverse-arrow formula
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

variable (F : Free k J ≃ₐ[k] Free k K)

theorem reverse_inner (a c : J) :
    (∑ b : K, E (incl k J) a (F.symm (letter k b))
        (E (base F.symm) b (F (letter k c)) (rev k c))) =
    if a=c then rev k c else 0 := by
  have h := E_change (incl k J) F.symm.toAlgHom a (F (letter k c)) (rev k c)
  change E (incl k J) a (F.symm (F (letter k c))) (rev k c) = _ at h
  rw [AlgEquiv.symm_apply_apply,E_letter] at h
  exact h.symm

theorem lift_rev_inv (a : J) : lift F.symm (lift F (rev k a)) = rev k a := by
  rw [lift_rev,revImage,map_sum]
  simp only [E_post,inverse_base,lift_rev,revImage,AlgEquiv.symm_symm,E_sum]
  rw [Finset.sum_comm]
  simp only [reverse_inner]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [if_pos rfl]
  · intro c _ h
    rw [if_neg (Ne.symm h)]

theorem lift_left : Function.LeftInverse (lift F.symm) (lift F) := by
  have h : (lift F.symm).comp (lift F) = AlgHom.id _ _ := by
    apply equal_on_letters
    intro t
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    rcases t with (a|a)|u
    · change lift F.symm (lift F (ori k a)) = ori k a
      rw [lift_ori,←AlgHom.comp_apply,inverse_base,incl_letter]
    · exact lift_rev_inv F a
    · cases u
      change lift F.symm (lift F (clock k J)) = clock k J
      rw [lift_clock,lift_clock]
  exact fun x => DFunLike.congr_fun h x

def bigEquiv : Big k J ≃ₐ[k] Big k K :=
  AlgEquiv.ofBijective (lift F) ⟨(lift_left F).injective,(lift_left F.symm).surjective⟩

theorem big_apply (x : Big k J) : bigEquiv F x = lift F x := rfl

theorem big_symm (x : Big k K) : (bigEquiv F).symm x = lift F.symm x := by
  apply (bigEquiv F).injective
  rw [AlgEquiv.apply_symm_apply,big_apply]
  exact (lift_left F.symm x).symm

#print axioms reverse_inner
#print axioms lift_left
#print axioms bigEquiv
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
