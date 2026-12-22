import HigherReconstruction.PeifferRightResolution
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # The ordinary syzygy characterization of a global-dimension bound
The input is stated entirely in terms of ordinary projective modules
over A (eventually Λᵐᵒᵖ). In particular neither Ext nor finite-generation
conditions on projective resolutions are postulated. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable (A : Type u) [Ring A]

def Syzygy : ℕ → ∀ (X : Type u) [AddCommGroup X] [Module A X], Prop
  | 0, X, _, _ => Module.Projective A X
  | n+1, X, _, _ => ∀ (P : Type u) [AddCommGroup P] [Module A P] [Module.Projective A P]
      (p : P →ₗ[A] X), Function.Surjective p → Syzygy n (LinearMap.ker p)

def ThirdProjective : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module A X], Syzygy A 3 X

variable (T : Type u) [CommRing T] [Algebra T A] [IsNoetherianRing T] [Module.Finite T A]

theorem finite_resolution (n : ℕ) (X : Type u) [AddCommGroup X] [Module T X]
    [Module A X] [IsScalarTower T A X] [Module.Finite T X] (h : Syzygy A n X) :
    Resolution T A X n := by
  induction n generalizing X with
  | zero =>
    haveI : Module.Projective A X := h
    exact Resolution.base X
  | succ n ih =>
    letI := Module.Finite.of_restrictScalars_finite T A X
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' A X
    haveI : Module.Finite T (LinearMap.ker p) :=
      Module.Finite.of_injective ((LinearMap.ker p).subtype.restrictScalars T)
        (LinearMap.ker p).subtype_injective
    have hk := ih (LinearMap.ker p) (h _ p hp)
    exact Resolution.step (LinearMap.ker p).subtype p (LinearMap.ker p).subtype_injective
      hp (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩) hk

theorem ThirdProjective.finite (h : ThirdProjective A) : ThreeBound T A := by
  intro X _ _ _ _ _
  exact ⟨3,le_rfl,finite_resolution A T 3 X (h X)⟩

#print axioms finite_resolution
#print axioms ThirdProjective.finite
end HigherReconstruction.FiniteQuotient

