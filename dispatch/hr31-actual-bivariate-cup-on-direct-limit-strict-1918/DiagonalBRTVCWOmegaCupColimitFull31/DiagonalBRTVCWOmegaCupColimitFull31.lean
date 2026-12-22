import HigherReconstruction.DiagonalBRTVCWOmegaCupColimitRightLift31
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupLeftStageTransition31

/-! Actual composition on both original SY module colimits, with
the exact finite-stage cup as its evaluation on the two injections.
This is a cochain-carrier bilinear product, not a dg category until
the differential, unit and associativity identities are checked. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier transitionStage)
open BoundedSingularStageComplex (stageChain)
open BoundedSingularHom (Limit j rise)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem cupColimit_j_rebase31 (q : ℤ) {v v' : ℕ} (h : v = v') (a : Carrier k A C v q) :
    j k A C q v' (cupStageRebase31 k q h a) = j k A C q v a := by
  cases h
  rfl

theorem cupColimit_rise_left31 (r s : ℤ) {t₀ t₁ : ℕ} (h : t₀ ≤ t₁)
    (a : Carrier k A B t₀ r) (uₒ : ℕ) (b : Carrier k B C uₒ s) :
    j k A C (r+s) (t₁+uₒ) (boundedCupStage31 k r s t₁ uₒ (rise k A B r t₀ t₁ h a) b) =
      j k A C (r+s) (t₀+uₒ) (boundedCupStage31 k r s t₀ uₒ a b) := by
  let step := fun n => (stageChain k A B n).app r
  change j k A C (r+s) (t₁+uₒ) (boundedCupStage31 k r s t₁ uₒ (GenericDiagram.along k step h a) b) = _
  induction h with
  | refl => rw [GenericDiagram.along_self]
  | @step v h ih =>
    rw [GenericDiagram.along_succ k step h a]
    let a₀ := GenericDiagram.along k step h a
    let z := boundedCupStage31 k r s (v+1) uₒ (transitionStage k r v a₀) b
    change j k A C (r+s) ((v+1)+uₒ) z = _
    have h₁ := (cupColimit_j_rebase31 k (r+s) (prefixAritySwap31 v uₒ) z).symm
    have h₂ := congrArg (j k A C (r+s) ((v+uₒ)+1))
      (boundedCupStage_transition_left31 k r s v uₒ a₀ b)
    have h₃ := cupColimit_j_successor31 k (r+s) (v+uₒ) (boundedCupStage31 k r s v uₒ a₀ b)
    exact h₁.trans (h₂.trans (h₃.trans ih))

theorem cupColimit_left_compatible31 (r s : ℤ) {t₀ t₁ : ℕ} (h : t₀ ≤ t₁)
    (a : Carrier k A B t₀ r) :
    cupWithStageLeftLinear31 k (C:=C) r s t₁ (rise k A B r t₀ t₁ h a) =
      cupWithStageLeftLinear31 k (C:=C) r s t₀ a := by
  apply Module.DirectLimit.hom_ext
  intro uₒ
  apply LinearMap.ext
  intro b
  change cupWithStageLeft31 k r s t₁ (rise k A B r t₀ t₁ h a) (j k B C s uₒ b) =
    cupWithStageLeft31 k r s t₀ a (j k B C s uₒ b)
  simp only [cupWithStageLeft_j31]
  exact cupColimit_rise_left31 k r s h a uₒ b

def boundedCupFull31 (r s : ℤ) :
    Limit k A B r →ₗ[k] Limit k B C s →ₗ[k] Limit k A C (r+s) :=
  Module.DirectLimit.lift k ℕ (fun t => Carrier k A B t r) (rise k A B r)
    (fun t => cupWithStageLeftLinear31 k (C:=C) r s t)
    (fun _ _ hij a => cupColimit_left_compatible31 k (C:=C) r s hij a)

theorem boundedCupFull_j_j31 (r s : ℤ) (t uₒ : ℕ) (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    boundedCupFull31 k r s (j k A B r t a) (j k B C s uₒ b) =
      j k A C (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) := by
  have h : boundedCupFull31 k (C:=C) r s (j k A B r t a) =
      cupWithStageLeftLinear31 k (C:=C) r s t a :=
    Module.DirectLimit.lift_of (f:=rise k A B r) _ _ a
  exact (LinearMap.congr_fun h (j k B C s uₒ b)).trans (cupWithStageLeft_j31 k r s t uₒ a b)

#print axioms cupColimit_j_rebase31
#print axioms cupColimit_rise_left31
#print axioms cupColimit_left_compatible31
#print axioms boundedCupFull31
#print axioms boundedCupFull_j_j31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
