import HigherReconstruction.MoserFormalFlow
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Coefficient-faithful product rule for an arbitrary bilinear pairing,
including pairings into a noncommutative endomorphism algebra. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow

open Finset Finset.Nat

variable {k E F G : Type*} [Field k]
variable [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
variable [AddCommGroup G] [Module k G]

def deriv {V : Type*} [AddCommGroup V] [Module k V] (a : ℕ → V) (n : ℕ) : V :=
  ((n+1 : ℕ) : k) • a (n+1)

def binConv (B : E →ₗ[k] F →ₗ[k] G) (a : ℕ → E) (b : ℕ → F) (n : ℕ) : G :=
  ∑ p ∈ antidiagonal n, B (a p.1) (b p.2)

theorem product_rule (B : E →ₗ[k] F →ₗ[k] G) (a : ℕ → E) (b : ℕ → F) (n : ℕ) :
    deriv (k:=k) (binConv B a b) n = binConv B (deriv (k:=k) a) b n + binConv B a (deriv (k:=k) b) n := by
  unfold deriv binConv
  rw [Finset.smul_sum]
  have split (p : ℕ × ℕ) (hp : p ∈ antidiagonal (n+1)) :
      ((n+1 : ℕ) : k) • B (a p.1) (b p.2) =
        (p.1 : k) • B (a p.1) (b p.2) + (p.2 : k) • B (a p.1) (b p.2) := by
    rw [← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_smul, zero_add, map_smul, LinearMap.smul_apply]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_smul, zero_add, map_smul]

#print axioms product_rule

end HigherReconstruction.Moser.FormalFlow
