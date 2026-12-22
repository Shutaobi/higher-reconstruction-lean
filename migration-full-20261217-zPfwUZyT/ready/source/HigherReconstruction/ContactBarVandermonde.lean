import HigherReconstruction.ContactBarBinomial
import Mathlib.Algebra.Polynomial.Roots

/-! The derivative equation of the polynomial binomial path.
Vandermonde follows directly from coefficients over k, and the two
one-variable interpolation steps are on the actual natural-cast grid. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Finset Finset.Nat Polynomial

variable (k : Type*) [Field k] [CharZero k]

omit [CharZero k] in
private theorem vandermonde_nat (m n q : ℕ) :
    ((m+n).choose q : k) = ∑ s ∈ antidiagonal q, (m.choose s.1 : k) * (n.choose s.2 : k) := by
  calc
    _ = ((X + 1 : k[X])^(m+n)).coeff q := by rw [coeff_X_add_one_pow]
    _ = ∑ s ∈ antidiagonal q, (m.choose s.1 : k) * (n.choose s.2 : k) := by
      rw [pow_add,coeff_mul]
      simp only [coeff_X_add_one_pow]

private theorem eq_of_eval_nat (P Q : k[X]) (h : ∀ n : ℕ, P.eval (n:k) = Q.eval (n:k)) : P = Q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
  rintro t ⟨j,rfl⟩
  rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,eval_sub,h,sub_self]

theorem binomial_shift_nat (m q : ℕ) :
    (binomial k q).comp (X + C (m:k)) =
      ∑ s ∈ antidiagonal q, C (m.choose s.1 : k) * binomial k s.2 := by
  apply eq_of_eval_nat k
  intro n
  rw [eval_comp,eval_add,eval_X,eval_C, ← Nat.cast_add, binomial_eval_nat,eval_finset_sum]
  rw [Nat.add_comm n m]
  simpa only [eval_mul,eval_C,binomial_eval_nat] using vandermonde_nat k m n q

theorem derivative_binomial (q : ℕ) :
    (binomial k q).derivative =
      ∑ s ∈ antidiagonal q,
        C ((binomial k s.2).derivative.eval 0) * binomial k s.1 := by
  apply eq_of_eval_nat k
  intro m
  have h := congrArg (fun p : k[X] => p.derivative.eval 0) (binomial_shift_nat k m q)
  dsimp only at h
  simp only [derivative_comp, derivative_X_add_C, one_mul, eval_comp,eval_add,eval_X,eval_C,
    zero_add,derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,eval_finset_sum,
    eval_mul] at h
  simpa only [eval_finset_sum,eval_mul,eval_C,binomial_eval_nat,mul_comm] using h

#print axioms binomial_shift_nat
#print axioms derivative_binomial
end HigherReconstruction.ContactFormal.BarLog
