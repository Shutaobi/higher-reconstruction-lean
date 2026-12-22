import HigherReconstruction.DiagonalBRTVCWOmegaCupColimitTransitionUnits31
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupRightStageTransition31

/-! Lift the actual finite bounded SY cup on the right to the real
module colimit. The left factor is still a bounded-stage
representative; no infinite arity sum is introduced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier transitionStage)
open BoundedSingularStageComplex (stageChain)
open BoundedSingularHom (Limit j rise)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem cupColimit_rise_right31 (r s : ℤ) (t : ℕ) (a : Carrier k A B t r)
    {u₀ u₁ : ℕ} (h : u₀ ≤ u₁) (b : Carrier k B C u₀ s) :
    j k A C (r+s) (t+u₁) (boundedCupStage31 k r s t u₁ a (rise k B C s u₀ u₁ h b)) =
      j k A C (r+s) (t+u₀) (boundedCupStage31 k r s t u₀ a b) := by
  let step := fun n => (stageChain k B C n).app s
  change j k A C (r+s) (t+u₁) (boundedCupStage31 k r s t u₁ a (GenericDiagram.along k step h b)) = _
  induction h with
  | refl => rw [GenericDiagram.along_self]
  | @step v h ih =>
    rw [GenericDiagram.along_succ k step h b]
    let b₀ := GenericDiagram.along k step h b
    change j k A C (r+s) (t+(v+1)) (boundedCupStage31 k r s t (v+1) a (transitionStage k s v b₀)) = _
    rw [boundedCupStage_transition_right31]
    exact (cupColimit_j_successor31 k (A:=A) (B:=C) (r+s) (t+v)
      (boundedCupStage31 k r s t v a b₀)).trans ih

def cupWithStageLeft31 (r s : ℤ) (t : ℕ) (a : Carrier k A B t r) :
    Limit k B C s →ₗ[k] Limit k A C (r+s) :=
  Module.DirectLimit.lift k ℕ (fun uₒ => Carrier k B C uₒ s) (rise k B C s)
    (fun uₒ => (j k A C (r+s) (t+uₒ)).comp (boundedCupBilinear31 k r s t uₒ a))
    (fun _ _ h b => cupColimit_rise_right31 k r s t a h b)

theorem cupWithStageLeft_j31 (r s : ℤ) (t uₒ : ℕ) (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    cupWithStageLeft31 k r s t a (j k B C s uₒ b) =
      j k A C (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) :=
  Module.DirectLimit.lift_of (f:=rise k B C s) _ _ b

def cupWithStageLeftLinear31 (r s : ℤ) (t : ℕ) :
    Carrier k A B t r →ₗ[k] Limit k B C s →ₗ[k] Limit k A C (r+s) where
  toFun := cupWithStageLeft31 k r s t
  map_add' a a' := by
    apply Module.DirectLimit.hom_ext
    intro uₒ
    apply LinearMap.ext
    intro b
    change cupWithStageLeft31 k r s t (a+a') (j k B C s uₒ b) =
      cupWithStageLeft31 k r s t a (j k B C s uₒ b) + cupWithStageLeft31 k r s t a' (j k B C s uₒ b)
    simp only [cupWithStageLeft_j31,boundedCupStage_add_left31,map_add]
  map_smul' c a := by
    apply Module.DirectLimit.hom_ext
    intro uₒ
    apply LinearMap.ext
    intro b
    change cupWithStageLeft31 k r s t (c • a) (j k B C s uₒ b) =
      c • cupWithStageLeft31 k r s t a (j k B C s uₒ b)
    simp only [cupWithStageLeft_j31,boundedCupStage_smul_left31,map_smul]

#print axioms cupColimit_rise_right31
#print axioms cupWithStageLeft31
#print axioms cupWithStageLeft_j31
#print axioms cupWithStageLeftLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
