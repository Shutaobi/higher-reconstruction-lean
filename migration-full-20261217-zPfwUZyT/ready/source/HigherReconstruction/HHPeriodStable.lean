import HigherReconstruction.HHPeriodSupport
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Stable endomorphisms as a finite quotient

Choose one finite free cover π. Its postcomposition image consists
exactly of the endomorphisms factoring through a finite free module.
The resulting quotient is finite over a Noetherian base. A scalar
annihilates the entire quotient precisely when it kills the identity class.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
namespace Support
open scoped Pointwise
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

structure Cover (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
  n : ℕ
  π : (Fin n → R) →ₗ[R] M
  onto : Function.Surjective π

def cover (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Cover R M :=
  Classical.choice (by
    obtain ⟨n,π,h⟩ := Module.Finite.exists_fin' R M
    exact ⟨⟨n,π,h⟩⟩)

namespace Cover
variable (c : Cover R M)

abbrev freePart : Submodule R (M →ₗ[R] M) :=
  LinearMap.range (LinearMap.compRight R c.π (M:=M))

abbrev stable := (M →ₗ[R] M) ⧸ c.freePart

theorem through (a : M →ₗ[R] M) :
    a ∈ c.freePart ↔ ∃ (n : ℕ) (i : M →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] M),
      p.comp i = a := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨c.n,i,c.π,hi⟩
  · rintro ⟨n,i,p,rfl⟩
    obtain ⟨t,e⟩ := Module.projective_lifting_property c.π p c.onto
    refine ⟨t.comp i,?_⟩
    change c.π.comp (t.comp i) = p.comp i
    rw [← LinearMap.comp_assoc,e]

theorem independent (c' : Cover R M) : c.freePart = c'.freePart :=
  SetLike.ext fun a => (c.through a).trans (c'.through a).symm

theorem finite [IsNoetherianRing R] [Module.Finite R M] : Module.Finite R c.stable := by
  infer_instance

theorem kills_iff (r : R) :
    r ∈ (⊤ : Submodule R c.stable).annihilator ↔
      ∃ i : M →ₗ[R] (Fin c.n → R), c.π.comp i = r • LinearMap.id := by
  rw [Submodule.mem_annihilator]
  constructor
  · intro h
    have t := h (c.freePart.mkQ LinearMap.id) Submodule.mem_top
    rw [← map_smul] at t
    exact (Submodule.Quotient.mk_eq_zero c.freePart).mp t
  · rintro ⟨i,e⟩ x _
    obtain ⟨a,rfl⟩ := c.freePart.mkQ_surjective x
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero c.freePart).mpr
    refine ⟨i.comp a,?_⟩
    change c.π.comp (i.comp a) = r • a
    rw [← LinearMap.comp_assoc,e]
    rfl

theorem away_iff (p : Ideal R) (hp : p.IsPrime) :
    p ∉ locus R c.stable ↔
      ∃ r ∉ p, ∃ i : M →ₗ[R] (Fin c.n → R), c.π.comp i = r • LinearMap.id := by
  constructor
  · intro h
    by_contra z
    apply h
    refine ⟨hp, ?_⟩
    intro r hr
    by_contra e
    exact z ⟨r,e,(c.kills_iff r).mp hr⟩
  · rintro ⟨r,hr,t⟩ h
    exact hr (h.2 ((c.kills_iff r).mpr t))

end Cover
end Support

end HigherReconstruction.Periodic
