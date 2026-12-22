import HigherReconstruction.HHPrimitiveSchur
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# The eigenvector input follows from algebraic closedness

Use only the literal root property of the base field. If f has no
eigenvector, every nonzero polynomial in f is injective by repeated
linear division. Evaluating on any nonzero vector would then embed
the infinite-dimensional polynomial space into a finite module.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Block
open Polynomial

universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

def RootCondition (k : Type u) [Field k] : Prop :=
  ∀ p : k[X], p.natDegree ≠ 0 → ∃ μ : k, p.IsRoot μ

theorem no_kernel (roots : RootCondition k) (f : V →ₗ[k] V)
    (no : ¬ ∃ μ : k, ∃ x : V, x ≠ 0 ∧ f x = μ • x)
    (p : k[X]) (hp : p ≠ 0) (x : V) (hx : x ≠ 0) : aeval f p x ≠ 0 := by
  by_cases h : p.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero h
    have ne : p.coeff 0 ≠ 0 := fun z => hp (e.trans (by rw [z,map_zero]))
    rw [e,aeval_C]
    exact smul_ne_zero ne hx
  obtain ⟨μ,hμ⟩ := roots p h
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr hμ
  have qne : q ≠ 0 := fun z => hp (eq.trans (by rw [z,mul_zero]))
  have smaller : q.natDegree < p.natDegree := by
    rw [eq,natDegree_mul (X_sub_C_ne_zero _) qne,natDegree_X_sub_C]
    omega
  have ih := no_kernel roots f no q qne x hx
  intro bad
  rw [eq,map_mul,map_sub,aeval_X,aeval_C,Module.End.mul_apply,LinearMap.sub_apply] at bad
  exact no ⟨μ,aeval f q x,ih,sub_eq_zero.mp bad⟩
termination_by p.natDegree

theorem eigen (roots : RootCondition k) : EigenInput k := by
  intro T _ _ _ _ f
  by_contra no
  obtain ⟨x,hx⟩ := exists_ne (0:T)
  let L : k[X] →ₗ[k] T := (LinearMap.applyₗ x).comp (aeval f).toLinearMap
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    exact Classical.byContradiction fun ne => no_kernel roots f no p ne x hx hp
  exact Polynomial.not_finite (R:=k) (FiniteDimensional.of_injective L inj)

end HigherReconstruction.HHPrimitive.Block
