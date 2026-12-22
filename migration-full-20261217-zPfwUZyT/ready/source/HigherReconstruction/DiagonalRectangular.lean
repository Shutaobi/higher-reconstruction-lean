import HigherReconstruction.DiagonalCurvedHom

/-!
# Graded finite-free modules with independent source and target bases

An exterior vector of length j has weight −j, so its coefficient in a
vector of degree n is supported at Laurent exponent (n+j)/2. A map has
degree q iff each of its columns has the corresponding degree.
-/

namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian DiagonalCurved

variable {A B C M N : Type*} [CommRing A] [AddCommGroup M]
    [Module (Periodic A) M] [Module A M] [IsScalarTower A (Periodic A) M]
    [AddCommGroup N] [Module (Periodic A) N] [Module A N] [IsScalarTower A (Periodic A) N]
    (b : Module.Basis B (Periodic A) M) (w : B → ℤ)
    (c : Module.Basis C (Periodic A) N) (v : C → ℤ)

def vectors (n : ℤ) : Submodule A M where
  carrier := {x | ∀ i, Mono (n + w i) (b.repr x i)}
  zero_mem' := by
    intro i
    rw [map_zero,Finsupp.zero_apply]
    exact Mono.zero _
  add_mem' := by
    intro x y hx hy i
    rw [map_add,Finsupp.add_apply]
    exact (hx i).add (hy i)
  smul_mem' := by
    intro a x hx i
    rw [← IsScalarTower.algebraMap_smul (Periodic A) a,map_smul,Finsupp.smul_apply,smul_eq_mul]
    have h := (Mono.base a).mul (hx i)
    rwa [zero_add] at h

theorem basis_mem (j : B) : b j ∈ vectors b w (-w j) := by
  classical
  intro i
  rw [Module.Basis.repr_self]
  by_cases h : j=i
  · subst i
    rw [Finsupp.single_eq_same,neg_add_cancel]
    exact Mono.one
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact Mono.zero _

def rect (n : ℤ) (f : M →ₗ[Periodic A] N) : Prop :=
  ∀ i j, Mono (n + v i - w j) (c.repr (f (b j)) i)

theorem vector_iff [Fintype B] (n : ℤ) (f : M →ₗ[Periodic A] N) :
    (∀ m x, x ∈ vectors b w m → f x ∈ vectors c v (m+n)) ↔ rect b w c v n f := by
  constructor
  · intro hf i j
    rw [show n+v i-w j = -w j+n+v i by omega]
    exact hf _ _ (basis_mem b w j) i
  · intro hf m x hx i
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
    apply Mono.sum
    intro j
    rw [show m+n+v i=(m+w j)+(n+v i-w j) by omega]
    exact (hx j).mul (hf i j)

theorem degree_on_vectors [Fintype B] {n : ℤ} {f : Module.End (Periodic A) M}
    (hf : degree b w n f) (m : ℤ) (x : M) (hx : x ∈ vectors b w m) :
    f x ∈ vectors b w (m+n) :=
  (vector_iff b w b w n f).mpr hf m x hx

#print axioms basis_mem
#print axioms vector_iff
#print axioms degree_on_vectors
end
end HigherReconstruction.DiagonalWeights
