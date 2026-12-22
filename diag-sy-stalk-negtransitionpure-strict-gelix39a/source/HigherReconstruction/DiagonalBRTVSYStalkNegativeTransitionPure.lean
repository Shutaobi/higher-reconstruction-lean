import HigherReconstruction.DiagonalBRTVSYStalkStageAction
import HigherReconstruction.DiagonalBRTVSYStalkIncomingOne

/-!
# The first nonzero negative signed transition on pure generators

For filtration n at an arbitrary target stage, label the adjacent
merges i=1,…,n and use sign (-1)^(q+i+1), where q is total degree.
Prepending increases filtration by one. The new i=1 merges the
prepended letter and the old first letter, and cancels against the
front action by StalkStages.front_merge. Old i maps to i+1, and the
last exterior face also shifts its exponent by one. This source
only proves the first nonzero q=-1 specialization, not the full
finite-sum indexing or its all-stage descent.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
open StalkStages (acts acts_one front_merge)
open OmegaKernel (actualActionLinear)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

/-- The degree minus one transition from the literal first target stage.
Its source carrier acquires one left normalized letter as well. -/
def negativeShiftOne :
    Tail k M N →ₗ[k] (stage k M 1 →ₗ[k] stage k N 2) :=
  -(LinearMap.lTensorHom (Reduced k R))

private theorem negativeShiftOne_pure (g : Tail k M N) (r : R) (x : stage k M 0) :
    negativeShiftOne k g (letter k r ⊗ₜ[k] x) = -(letter k r ⊗ₜ[k] g x) := rfl

/-- At target stage two, the degree-minus-one exterior differential
has raw signs +,-,+. Read it on the actual signed transition and
compare it with the positive transition of the accepted d₁⁻¹. The
cancellation invokes the symbolic-stage front/merge theorem. -/
theorem first_negative_transition_pure (g : Tail k M N) (r a : R) (x : stage k M 0) :
    acts k N 2 r (negativeShiftOne k g (letter k a ⊗ₜ[k] x)) -
        negativeShiftOne k g (letter k (r*a) ⊗ₜ[k] x) +
        negativeShiftOne k g (letter k r ⊗ₜ[k] action k M a x) =
    transition k 1 (incomingOne k g) (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) := by
  calc
    _ = (-(acts k N 2 r (letter k a ⊗ₜ[k] g x)) +
          (show stage k N 2 from letter k (r*a) ⊗ₜ[k] g x)) -
        (show stage k N 2 from letter k r ⊗ₜ[k] g (action k M a x)) := by
      simp only [negativeShiftOne_pure, map_neg, sub_neg_eq_add]
      exact (sub_eq_add_neg _ _).symm
    _ = (show stage k N 2 from letter k r ⊗ₜ[k] actualActionLinear k R N a (g x)) -
        (show stage k N 2 from letter k r ⊗ₜ[k] g (action k M a x)) := by
      rw [front_merge k N 1 r a (g x), acts_one]
    _ = _ := by
      rw [transition_pure, incomingOne_pure, TensorProduct.tmul_sub]

#print axioms first_negative_transition_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
