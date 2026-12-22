import HigherReconstruction.ContactPositiveWeight
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum

/-! Finite binomial polynomials for a nilpotent bar automorphism.
Their derivative at zero is the genuine scalar logarithm coefficient. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Polynomial Finset

variable (k : Type*) [Field k] [CharZero k]

def falling : ℕ → k[X]
  | 0 => 1
  | n+1 => falling n * (X - C (n : k))

theorem falling_eval_nat (m n : ℕ) :
    (falling k n).eval (m : k) = m.descFactorial n := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
    by_cases h : m < n
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp
    · rw [Nat.cast_mul, Nat.cast_sub (le_of_not_gt h), mul_comm]

theorem falling_zero_succ (n : ℕ) : (falling k (n+1)).eval 0 = 0 := by
  simpa using (falling_eval_nat k 0 (n+1))

theorem falling_deriv_zero_succ (n : ℕ) :
    (falling k (n+1)).derivative.eval 0 = (-1 : k)^n * (n.factorial : k) := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling, derivative_mul, eval_add, eval_mul, eval_mul,
      falling_zero_succ, zero_mul, add_zero, ih, eval_sub, eval_X, eval_C,
      zero_sub, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

def binomial (n : ℕ) : k[X] := C (n.factorial : k)⁻¹ * falling k n

theorem binomial_eval_nat (m n : ℕ) : (binomial k n).eval (m : k) = (m.choose n : k) := by
  rw [binomial, eval_mul, eval_C, falling_eval_nat, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast n.factorial_ne_zero

theorem binomial_at_zero (n : ℕ) : (binomial k n).eval 0 = if n=0 then 1 else 0 := by
  rw [show (0:k) = (0:ℕ) by simp, binomial_eval_nat]
  cases n <;> simp

omit [CharZero k] in
theorem binomial_deriv_at_zero_zero : (binomial k 0).derivative.eval 0 = 0 := by
  simp [binomial,falling]

theorem binomial_deriv_at_zero_succ (n : ℕ) :
    (binomial k (n+1)).derivative.eval 0 = (-1:k)^n / ((n+1:ℕ):k) := by
  rw [binomial, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C,
    falling_deriv_zero_succ, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n+1:ℕ):k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial:k) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

#print axioms binomial_eval_nat
#print axioms binomial_deriv_at_zero_succ
end HigherReconstruction.ContactFormal.BarLog
