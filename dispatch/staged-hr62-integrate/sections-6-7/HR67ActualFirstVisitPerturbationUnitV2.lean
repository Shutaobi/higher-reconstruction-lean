import HigherReconstruction.HR67ActualFirstVisitHContract

/-! The actual internal differential preserves h-count and the
first-visit transpose raises h-count by one. Thus the inverse of
1+internal·S is recursive on the actual product, without a length
completion, finiteness of the potential, or an arrow-row hypothesis. -/
noncomputable section
namespace HigherReconstruction.PCDual.Path.Model
open CompletedFiltration CompletedQuotient PCTensor
universe u
variable {k V I J : Type u} [Field k] [AddCommGroup V] [Module k V]
  {A : Discrete k V} {D : Pointed A} {q : GradedQuiver I J} {e : I}
  (M : Model q e D)

def nativeFirstVisitStepAt (j : ℕ) :
    D.corners.pieces.At j →ₗ[k] D.corners.pieces.At (j+1) :=
  (D.corners.pieces.term (j+1)).d.comp (transpose (M.gate.merge.hw j))

def nativeFirstVisitStep : Module.End k D.corners.pieces.Total :=
  D.corners.pieces.internal.comp M.nativeFirstVisitH

theorem nativeFirstVisitStep_zero (x : D.corners.pieces.Total) :
    M.nativeFirstVisitStep x 0 = 0 := by
  change (D.corners.pieces.term 0).d (M.nativeFirstVisitH x 0) = 0
  rw [M.nativeFirstVisitH_zero, map_zero]

theorem nativeFirstVisitStep_succ (x : D.corners.pieces.Total) (j : ℕ) :
    M.nativeFirstVisitStep x (j+1) = M.nativeFirstVisitStepAt j (x j) := rfl

def nativeFirstVisitInvAt :
    (j : ℕ) → D.corners.pieces.Total →ₗ[k] D.corners.pieces.At j
  | 0 => LinearMap.proj 0
  | j+1 => LinearMap.proj (j+1) -
      (M.nativeFirstVisitStepAt j).comp (nativeFirstVisitInvAt j)

def nativeFirstVisitInv : Module.End k D.corners.pieces.Total :=
  LinearMap.pi M.nativeFirstVisitInvAt

theorem nativeFirstVisitInv_zero (x : D.corners.pieces.Total) :
    M.nativeFirstVisitInv x 0 = x 0 := rfl

theorem nativeFirstVisitInv_succ (x : D.corners.pieces.Total) (j : ℕ) :
    M.nativeFirstVisitInv x (j+1) =
      x (j+1) - M.nativeFirstVisitStepAt j (M.nativeFirstVisitInv x j) := rfl

theorem nativeFirstVisitInv_right (x : D.corners.pieces.Total) :
    M.nativeFirstVisitInv x + M.nativeFirstVisitStep (M.nativeFirstVisitInv x) = x := by
  funext j
  match j with
  | 0 => rw [Pi.add_apply, M.nativeFirstVisitStep_zero, M.nativeFirstVisitInv_zero, add_zero]
  | j+1 =>
    rw [Pi.add_apply, M.nativeFirstVisitStep_succ, M.nativeFirstVisitInv_succ,
      sub_add_cancel]

theorem nativeFirstVisitInv_left (x : D.corners.pieces.Total) :
    M.nativeFirstVisitInv (x + M.nativeFirstVisitStep x) = x := by
  funext j
  induction j with
  | zero =>
    rw [M.nativeFirstVisitInv_zero, Pi.add_apply, M.nativeFirstVisitStep_zero, add_zero]
  | succ j ih =>
    rw [M.nativeFirstVisitInv_succ, Pi.add_apply, M.nativeFirstVisitStep_succ,
      ih, add_sub_cancel_right]

/-- The actual perturbation operator, not a new dg or a comparison. -/
def nativeFirstVisitPerturbationUnit : D.corners.pieces.Total ≃ₗ[k] D.corners.pieces.Total where
  toLinearMap := LinearMap.id + M.nativeFirstVisitStep
  invFun := M.nativeFirstVisitInv
  left_inv := by
    intro x
    change M.nativeFirstVisitInv ((LinearMap.id + M.nativeFirstVisitStep) x) = x
    rw [LinearMap.add_apply, LinearMap.id_apply]
    exact M.nativeFirstVisitInv_left x
  right_inv := by
    intro x
    change (LinearMap.id + M.nativeFirstVisitStep) (M.nativeFirstVisitInv x) = x
    rw [LinearMap.add_apply, LinearMap.id_apply]
    exact M.nativeFirstVisitInv_right x

#print axioms nativeFirstVisitInv_left
#print axioms nativeFirstVisitInv_right
#print axioms nativeFirstVisitPerturbationUnit
end HigherReconstruction.PCDual.Path.Model
end
