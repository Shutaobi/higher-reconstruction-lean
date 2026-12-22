import HigherReconstruction.KYNatural
import HigherReconstruction.KYLinear

/-!
# Mixed derivatives and composition on the output side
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

variable (f : Free k J →ₐ[k] Free k K) (g : Free k K →ₐ[k] Free k L) (i : J)

theorem E_post (x : Free k J) (z : Free k K) :
    g (E f i x z) = E (g.comp f) i x (g z) := by
  refine series_induction (P:=fun u => ∀ v, g (E f i u v) = E (g.comp f) i u (g v))
    ?_ ?_ ?_ ?_ ?_ x z
  · intro v
    rw [E_one,E_one,map_zero]
  · intro a b ha hb v
    rw [E_add₁,E_add₁,map_add,ha,hb]
  · intro r u hu v
    rw [E_smul₁,E_smul₁,map_smul,hu]
  · intro a u hu v
    rw [E_prepend,E_prepend,map_add,hu,map_mul]
    simp only [AlgHom.comp_apply,apply_ite g,map_mul,map_zero]
  · intro a ha v
    refine extend_eq (f:=fun u => g (E f i u v)) (g:=fun u => E (g.comp f) i u (g v))
      ?_ (fun u t _ => E_gap _ _ u t _) a ?_
    · intro u t n h
      rw [←map_sub]
      exact order_map g (E_gap f i u t v h)
    · intro n
      obtain ⟨u,hu,hv⟩ := ha n
      exact ⟨u,hu v,hv⟩

theorem E_source (x z : Free k J) :
    E f i x (f z) = f (D i x z) := by
  refine series_induction (P:=fun u => ∀ v, E f i u (f v) = f (D i u v))
    ?_ ?_ ?_ ?_ ?_ x z
  · intro v
    rw [E_one,D_one,map_zero]
  · intro a b ha hb v
    rw [E_add₁,D_add₁,map_add,ha,hb]
  · intro r u hu v
    rw [E_smul₁,D_smul₁,map_smul,hu]
  · intro a u hu v
    rw [E_prepend,D_prepend,map_add,←map_mul f v,hu]
    simp only [apply_ite f,map_mul,map_zero]
  · intro a ha v
    refine extend_eq (f:=fun u => E f i u (f v)) (g:=fun u => f (D i u v))
      (fun u t _ => E_gap _ _ u t _) ?_ a ?_
    · intro u t n h
      rw [←map_sub,←D_sub₁]
      exact order_map f (D_first _ _ _ h)
    · intro n
      obtain ⟨u,hu,hv⟩ := ha n
      exact ⟨u,hu v,hv⟩

#print axioms E_source
#print axioms E_post
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
