import HigherReconstruction.GCRecognize
import HigherReconstruction.MoserWordSubstitution

/-!
# A compatible jet equivalence is an actual augmented algebra isomorphism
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

open HigherReconstruction.Moser.InverseLimit (JetTower WordSeries)

def toWord (x : Free k J) : WordSeries k J := x

/-- The precise conclusion supplied by the jet comparison step. -/
def JetWitness (x y : Free k J) : Prop :=
  ∃ A : JetTower k J (fun _ : J => 1),
      ArrowApprox (fun _ : J => 1) (allComms k (fun _ : J => 1))
        ((A.toEquiv (toWord x)).val - (toWord y).val)

def CyEq (x y : Free k J) : Prop :=
  ArrowApprox (order J) (allComms k (order J)) ((asFormal x).val - (asFormal y).val)

def towerEquiv (A : JetTower k J (order J)) : Free k J ≃ₐ[k] Free k J where
  toFun := A.toEquiv
  invFun := A.toEquiv.symm
  left_inv := A.toEquiv.left_inv
  right_inv := A.toEquiv.right_inv
  map_add' := A.sum
  map_mul' := A.product
  commutes' := by
    intro r
    exact (A.smul r _).trans (congrArg (fun x : Free k J => r • x) A.one)

theorem tower_aug (A : JetTower k J (order J)) (x : Free k J) :
    augFree k J (towerEquiv A x) = augFree k J x :=
  DFunLike.congr_fun (A.augmentation x) []

variable [Fintype J] {K : Type u} [Fintype K]

theorem augmented (F : Free k J ≃ₐ[k] Free k K) (x : Free k J) :
    augFree k K (F x) = augFree k J x := by
  have hz : Van 1 (x - algebraMap k (Free k J) (augFree k J x)) := by
    rw [Van.one,map_sub,AlgHom.commutes]
    exact sub_self _
  have hs := Van.one.mp (change_order F hz)
  rw [map_sub,AlgEquiv.commutes,map_sub,AlgHom.commutes] at hs
  exact sub_eq_zero.mp hs

theorem tower_lift {x y : Free k J} (h : JetWitness x y) :
    ∃ F : Free k J ≃ₐ[k] Free k J,
      (∀ t, augFree k J (F t) = augFree k J t) ∧
      (∀ n t, Van n (F t) ↔ Van n t) ∧ CyEq (F x) y := by
  obtain ⟨A,hA⟩ := h
  refine ⟨towerEquiv A,tower_aug A,?_,hA⟩
  intro n t
  rw [←power_iff,(freePres k J).equiv_iff,power_iff]

theorem cy_ideal {x y : Free k J} (h : CyEq x y) :
    jac (order J) (asFormal x).val = jac (order J) (asFormal y).val :=
  jac_congr (w:=order J) (fun _ => Nat.zero_lt_succ 0)
    (asFormal x).property (asFormal y).property h

#print axioms tower_lift
#print axioms augmented
#print axioms cy_ideal
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
