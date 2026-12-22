import HigherReconstruction.JSExt
import HigherReconstruction.CompletedBarFiniteAdic
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
The canonical adic-completion comparison on Ext² and its two functorial squares.
The completed arrow is mathlib's inverse-limit map, not defined by transporting
through the isomorphism. Each square is true without finiteness or completeness.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Odd.ExtTwo.Free
open IsLocalRing
universe u
variable (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X]
set_option maxHeartbeats 460000

abbrev Completed (I : Ideal R) := AdicCompletion I (Ext R X)

def inducedCompleted (I : Ideal R) (a : Module.End R X) :=
  AdicCompletion.map I (inducedBy R X a)

theorem completed_square (I : Ideal R) (a : Module.End R X) (x : Ext R X) :
    inducedCompleted R X I a (AdicCompletion.of I (Ext R X) x) =
      AdicCompletion.of I (Ext R X) (inducedBy R X a x) :=
  Subtype.ext rfl

variable [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [Module.Finite R X]

theorem complete_ext : IsAdicComplete (maximalIdeal R) (Ext R X) := by
  letI := finite_ext R X
  exact CompletedBarFiniteAdic.finite_complete_maximal (Ext R X)

def completion : Ext R X ≃ₗ[R] Completed R X (maximalIdeal R) := by
  letI := complete_ext R X
  exact LinearEquiv.ofBijective (AdicCompletion.of (maximalIdeal R) (Ext R X))
    (CompletedBarAdicTower.native_of_bijective R (Ext R X) (maximalIdeal R))

theorem completion_is_of (x : Ext R X) :
    completion R X x = AdicCompletion.of (maximalIdeal R) (Ext R X) x := rfl

theorem completion_natural (a : Module.End R X) (x : Ext R X) :
    completion R X (inducedBy R X a x) =
      inducedCompleted R X (maximalIdeal R) a (completion R X x) :=
  (completed_square R X _ a x).symm

theorem inverse_natural (a : Module.End R X) (x : Completed R X (maximalIdeal R)) :
    (completion R X).symm (inducedCompleted R X (maximalIdeal R) a x) =
      inducedBy R X a ((completion R X).symm x) := by
  obtain ⟨v,rfl⟩ := (completion R X).surjective x
  rw [←completion_natural,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

#print axioms inducedCompleted
#print axioms completed_square
#print axioms complete_ext
#print axioms completion
#print axioms completion_is_of
#print axioms completion_natural
#print axioms inverse_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Odd.ExtTwo.Free
