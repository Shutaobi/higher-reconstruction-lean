import HigherReconstruction.HHLinearResolved
import HigherReconstruction.HHSemiNormal

/-!
# Signed duality independent of both choices of K-projective resolution

The comparison square for replacements of either resolution is proved,
not taken as part of the interface. As in HHBarResolved the two underlying
universes here are synchronized so both dg modules are admissible targets
in the definition of K-projectivity.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap HHArityCone HHArityCone.Opposite
noncomputable section
universe u
variable {k A R Q S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    {N : Model k A R} {P : DGSide N Q} {U : RightAct k R S} {W : RightAct k R T}
    (D : Resolution P U) (E : Resolution (oppositeSide P) (dualAct W))

def resolvedOpposite (p : ℤ) :
    ResolvedH D W p ≃ₗ[k] ResolvedH E (dualAct U) p :=
  (normalToResolved D W p).symm.trans
    ((normalOpposite P U W p).trans (normalToResolved E (dualAct U) p))

theorem resolvedOpposite_normal (p : ℤ) (x : NormalH P U W p) :
    resolvedOpposite D E p (normalToResolved D W p x) =
      normalToResolved E (dualAct U) p (normalOpposite P U W p x) := by
  simp only [resolvedOpposite, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem resolvedOpposite_change (D' : Resolution P U)
    (E' : Resolution (oppositeSide P) (dualAct W)) (p : ℤ) (x : ResolvedH D W p) :
    transitionLinear E E' (dualAct U) p (resolvedOpposite D E p x) =
      resolvedOpposite D' E' p (transitionLinear D D' W p x) := by
  obtain ⟨y,rfl⟩ := (normalToResolved D W p).surjective x
  rw [resolvedOpposite_normal,normalToResolved_change,normalToResolved_change,
    resolvedOpposite_normal]

theorem resolvedOpposite_finrank (p : ℤ) :
    Module.finrank k (ResolvedH D W p) = Module.finrank k (ResolvedH E (dualAct U) p) :=
  (resolvedOpposite D E p).finrank_eq

end
end HigherReconstruction.HHSemi
