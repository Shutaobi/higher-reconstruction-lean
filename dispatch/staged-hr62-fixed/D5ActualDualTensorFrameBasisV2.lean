import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! A finite projective module gives an actual dual frame, without
choosing it free or changing its scalar ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u v w
variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
variable {I : Type v} [Fintype I]

theorem actualDualFrame_dualExpansion (p : I → M) (q : I → Module.Dual R M)
    (hpq : ∀ x : M, ∑ j, q j x • p j = x) (f : Module.Dual R M) :
    (∑ j, f (p j) • q j) = f := by
  apply LinearMap.ext
  intro x
  have h := congrArg f (hpq x)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  calc
    _ = ∑ j, f (p j) * q j x := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ j, q j x * f (p j) := Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = f x := h

theorem actualFiniteProjective_has_dualFrame [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (p : Fin n → M) (q : Fin n → Module.Dual R M),
      ∀ x : M, ∑ j, q j x • p j = x := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  let unit (j : Fin n) : Fin n → R := Pi.single j (1 : R)
  refine ⟨n, fun j => f (unit j), fun j => (LinearMap.proj j).comp g, ?_⟩
  intro x
  have hsum : (∑ j : Fin n, g x j • unit j) = g x := by
    funext k
    simp [unit, Pi.single_apply, mul_ite]
  have hfg : f (g x) = x :=
    congrArg (fun h : M →ₗ[R] M => h x) hg
  calc
    _ = f (∑ j : Fin n, g x j • unit j) := by
      simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.proj_apply]
    _ = f (g x) := congrArg f hsum
    _ = x := hfg

#print axioms actualDualFrame_dualExpansion
#print axioms actualFiniteProjective_has_dualFrame
end HigherReconstruction.D5ActualAffine
end
