import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Exponentials of nilpotent operators on the nose: the convolution identity

The scalar t is built in, so this also applies to t = −1. No completeness
or convergence assumption, and no combinatorial choice of signs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.FlowExp
open Finset
variable {k U V W : Type*} [Field k] [CharZero k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (P : Module.End k U) (Q : Module.End k V) (D : Module.End k W)
    (f : U →ₗ[k] V →ₗ[k] W)
    (u : U) (v : V) (w : W) (t : k)

def term (P : Module.End k U) (u : U) (t : k) (n : ℕ) :=
  (t^n / (n.factorial : k)) • (⇑P)^[n] u

theorem initial : term P u t 0 = u := by simp [term]

theorem recurrence (n : ℕ) :
    ((n+1 : ℕ) : k) • term P u t (n+1) = t • P (term P u t n) := by
  rw [term,term,Function.iterate_succ_apply',map_smul,smul_smul,smul_smul]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hn : ((n+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp

def convolution (x : ℕ → U) (y : ℕ → V) (n : ℕ) : W :=
  ∑ ij ∈ antidiagonal n, f (x ij.1) (y ij.2)

omit [CharZero k] in
theorem split (x : ℕ → U) (y : ℕ → V) (n : ℕ) :
    ((n+1 : ℕ) : k) • convolution f x y (n+1) =
      (∑ ij ∈ antidiagonal n, f (((ij.1+1 : ℕ) : k) • x (ij.1+1)) (y ij.2)) +
      (∑ ij ∈ antidiagonal n, f (x ij.1) (((ij.2+1 : ℕ) : k) • y (ij.2+1))) := by
  have e : ((n+1 : ℕ) : k) • convolution f x y (n+1) =
      (∑ ij ∈ antidiagonal (n+1), f ((ij.1 : k) • x ij.1) (y ij.2)) +
      (∑ ij ∈ antidiagonal (n+1), f (x ij.1) ((ij.2 : k) • y ij.2)) := by
    rw [convolution,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have eq : ((n+1 : ℕ) : k) = (ij.1 : k) + (ij.2 : k) := by
      rw [←Nat.cast_add,Finset.mem_antidiagonal.mp hij]
    rw [eq,add_smul,map_smul,LinearMap.smul_apply,map_smul]
  rw [e,Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ' (f:=fun ij => f (x ij.1) ((ij.2:k) • y ij.2))]
  simp only [Nat.cast_zero,zero_smul,map_zero,LinearMap.zero_apply,zero_add]

#print axioms recurrence
#print axioms split
end HigherReconstruction.Characteristic.FlowExp
end
