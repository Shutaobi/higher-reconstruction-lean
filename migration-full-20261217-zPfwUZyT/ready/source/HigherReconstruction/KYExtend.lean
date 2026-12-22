import HigherReconstruction.KYBase
import HigherReconstruction.KYChange

/-!
# Right change of arrows on the completed graded alphabet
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

abbrev Big (k J : Type u) [Field k] := Free k (Tag J)

def ori (k : Type u) [Field k] (a : J) : Big k J := letter k (original a)
def rev (k : Type u) [Field k] (a : J) : Big k J := letter k (reverse a)
def clock (k J : Type u) [Field k] [Fintype J] : Big k J := letter k (time PUnit.unit)

def incl (k J : Type u) [Field k] [Fintype J] : Free k J →ₐ[k] Big k J :=
  rename k original

theorem incl_letter (k : Type u) [Field k] (a : J) :
    incl k J (letter k a) = ori k a := rename_letter k original a

variable (F : Free k J ≃ₐ[k] Free k K)

def base : Free k J →ₐ[k] Big k K := (incl k K).comp F.toAlgHom

omit [Fintype J] in
theorem base_apply (x : Free k J) : base F x = incl k K (F x) := rfl

def revImage (a : J) : Big k K :=
  ∑ b : K, E (base F) a (F.symm (letter k b)) (rev k b)

def assign : Tag J → Big k K := Sum.elim
  (Sum.elim (fun a => base F (letter k a)) (revImage F)) (fun _ => clock k K)

theorem assign_order (t : Tag J) : Van 1 (assign F t) := by
  rcases t with (a|a)|u
  · exact positive (base F) a
  · exact van_sum (fun b : K => E_second (base F) a (F.symm (letter k b)) (rev k b)
      (letter_order k (reverse b)))
  · exact letter_order k (time PUnit.unit)

def lift : Big k J →ₐ[k] Big k K := hom (assign_order F)

theorem lift_ori (a : J) : lift F (ori k a) = base F (letter k a) :=
  hom_letter (assign_order F) (original a)

theorem lift_rev (a : J) : lift F (rev k a) = revImage F a :=
  hom_letter (assign_order F) (reverse a)

theorem lift_clock : lift F (clock k J) = clock k K :=
  hom_letter (assign_order F) (time PUnit.unit)

theorem lift_incl (x : Free k J) : lift F (incl k J x) = base F x := by
  have h : (lift F).comp (incl k J) = base F := by
    apply equal_on_letters
    intro a
    rw [AlgHom.comp_apply,incl_letter,lift_ori]
  exact DFunLike.congr_fun h x

theorem inverse_base : (lift F.symm).comp (base F) = incl k J := by
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply,base_apply,lift_incl,base_apply,AlgEquiv.symm_apply_apply]

#print axioms assign_order
#print axioms lift_incl
#print axioms inverse_base
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
