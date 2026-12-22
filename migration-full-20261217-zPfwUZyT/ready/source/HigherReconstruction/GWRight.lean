import HigherReconstruction.GWCyclic

/-!
# Conjugating a compatible tower back to the two original presentations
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

namespace Weights
open Chain
variable {w : J → ℕ}

variable {K L : Type u}

/-- Right equivalence in the completed algebra, allowing two different loop alphabets.
The filtration condition is exact in both directions. -/
def Right (x : Free k J) (y : Free k K) : Prop :=
  ∃ F : Free k J ≃ₐ[k] Free k K,
    (∀ t, augFree k K (F t) = augFree k J t) ∧
    (∀ n t, Van n (F t) ↔ Van n t) ∧ CyEq (F x) y

variable [Fintype J] [Fintype K] [Fintype L]

theorem right_mk {x : Free k J} {y : Free k K}
    (F : Free k J ≃ₐ[k] Free k K) (h : CyEq (F x) y) : Right x y := by
  refine ⟨F,augmented F,?_,h⟩
  intro n t
  rw [←power_iff,(freePres k J).equiv_iff,power_iff]

theorem right_jacobian {x : Free k J} {y : Free k K} (h : Right x y) :
    ∃ F : Free k J ≃ₐ[k] Free k K, CyEq (F x) y ∧
      Jsub (asFormal y).val = (Jsub (asFormal x).val).map F.toLinearMap := by
  obtain ⟨F,_,_,hc⟩ := h
  refine ⟨F,hc,?_⟩
  rw [←jacobian_eq F]
  apply Submodule.ext
  intro z
  change (asFormal z).val ∈ jac (order K) _ ↔ (asFormal z).val ∈ jac (order K) _
  rw [cy_ideal hc]

theorem tower_preserves (x y : Free k J) (h : JetWitness x y)
    (e : jac (order J) (asFormal x).val = jac (order J) (asFormal y).val) :
    ∃ F : Free k J ≃ₐ[k] Free k J, CyEq (F x) y ∧
      Jsub (asFormal x).val = (Jsub (asFormal x).val).map F.toLinearMap := by
  obtain ⟨F,hc,hF⟩ := right_jacobian (x:=x) (y:=y) (tower_lift h)
  refine ⟨F,hc,?_⟩
  rw [←hF]
  apply Submodule.ext
  intro z
  change (asFormal z).val ∈ jac (order J) _ ↔ (asFormal z).val ∈ jac (order J) _
  rw [e]

theorem conjugated (x : Free k J) (y : Free k L)
    (F : Free k J ≃ₐ[k] Free k K) (E : Free k L ≃ₐ[k] Free k K)
    (h : JetWitness (F x) (E y)) : Right x y := by
  obtain ⟨g,_,_,hg⟩ := tower_lift h
  refine right_mk ((F.trans g).trans E.symm) ?_
  have he := map_cyclic E.symm hg
  rw [AlgEquiv.symm_apply_apply] at he
  exact he

#print axioms right_jacobian
#print axioms tower_preserves
#print axioms conjugated
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
