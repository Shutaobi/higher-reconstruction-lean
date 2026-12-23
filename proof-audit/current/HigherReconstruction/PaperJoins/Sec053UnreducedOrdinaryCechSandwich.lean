import HigherReconstruction.PaperJoins.Sec053OrdinaryHHFullDualActions
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCechToAlgebraicOmega

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
open FiniteQuotient D5Contact.Formal.Geometry ResidueDual
universe u
variable {k R M D : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (P : Parameter k (Stable R M) D)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) P)

/-- On precisely the quotient's full algebraic dual, multiply on the
unreduced original ring before evaluating the same functional. -/
def UnreducedSandwichValues53 : Prop :=
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  let j : Omega k D ≃ₗ[k] (Loc.H l.t (Stable R M) →ₗ[k] k) :=
    omegaOnUnreducedCech51 AlgEquiv.refl P l
  letI := centreRead53 (Subring.center D) j
  let b : _root_.HigherReconstruction.FixedPhi.Actions k (Subring.center D)
      (Stable R M) (Loc.H l.t (Stable R M) →ₗ[k] k) :=
    actionsRead53 (A:=Stable R M) (X:=Omega k D) P.actions j
  ∀ (x y : Stable R M) (v : Loc.H l.t (Stable R M) →ₗ[k] k) (z : Loc.H l.t (Stable R M)),
    b.right (b.left x v) y z =
      v (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)) z)

theorem originalUnreducedOrdinarySandwich53 : UnreducedSandwichValues53 P l := by
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  let j : Omega k D ≃ₗ[k] (Loc.H l.t (Stable R M) →ₗ[k] k) :=
    omegaOnUnreducedCech51 AlgEquiv.refl P l
  intro x y v z
  change j (P.actions.right (j.symm (j (P.actions.left x (j.symm v)))) y) z = _
  have t := omegaOnUnreducedCech_both51 AlgEquiv.refl P l x y (j.symm v) z
  calc
    j (P.actions.right (j.symm (j (P.actions.left x (j.symm v)))) y) z =
        j (P.actions.right (P.actions.left x (j.symm v)) y) z :=
      congrArg (fun w : Omega k D => j (P.actions.right w y) z)
        (j.symm_apply_apply (P.actions.left x (j.symm v)))
    _ = j (j.symm v) (Loc.onH l.t (Stable R M)
        ((LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)) z) := t
    _ = v (Loc.onH l.t (Stable R M)
        ((LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)) z) :=
      congrArg (fun f : Loc.H l.t (Stable R M) →ₗ[k] k =>
        f (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)) z))
        (j.apply_symm_apply v)

#print axioms originalUnreducedOrdinarySandwich53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
end
