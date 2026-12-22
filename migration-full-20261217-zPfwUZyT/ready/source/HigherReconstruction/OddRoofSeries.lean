import HigherReconstruction.OddRoofLie

/-! Formal power series with possibly noncommutative operator coefficients.
Finite convolution, coefficient Leibniz rule and uniqueness of the
linear ODE; no interchange of two infinite sums. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Series
open Finset
variable {R : Type*} [Ring R]
set_option maxHeartbeats 900000

def star (a b : ℕ → R) (n : ℕ) : R := ∑ i ∈ range (n+1), a i * b (n-i)

theorem star_zero (a b : ℕ → R) : star a b 0 = a 0 * b 0 := by simp [star]

variable (k : Type*) [Field k] [Algebra k R]

def slope (a : ℕ → R) (n : ℕ) := ((n:k)+1) • a (n+1)

theorem leibniz (a b : ℕ → R) (n : ℕ) :
    slope k (star a b) n = star (slope k a) b n + star a (slope k b) n := by
  have split (i : ℕ) (hi : i ∈ range (n+1+1)) :
      ((n:k)+1) • (a i * b (n+1-i)) =
        (i:k) • (a i * b (n+1-i)) + ((n+1-i:ℕ):k) • (a i * b (n+1-i)) := by
    have h := mem_range.mp hi
    rw [← add_smul,← Nat.cast_add,Nat.add_sub_of_le (by omega),Nat.cast_succ]
  rw [slope,star,Finset.smul_sum,Finset.sum_congr rfl split,Finset.sum_add_distrib]
  rw [sum_range_succ',sum_range_succ (fun i => ((n+1-i:ℕ):k) • (a i*b (n+1-i))) (n+1)]
  simp only [Nat.cast_zero,zero_smul,add_zero,Nat.sub_self,Nat.succ_sub_succ_eq_sub,
    Nat.cast_succ,star,slope,smul_mul_assoc,mul_smul_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,Nat.cast_succ]

theorem connection {a b : ℕ → R} {L M N : R}
    (ha : ∀ n, slope k a n = L*a n - a n*M)
    (hb : ∀ n, slope k b n = M*b n - b n*N) (n : ℕ) :
    slope k (star a b) n = L*star a b n - star a b n*N := by
  rw [leibniz,star,star,star,← sum_add_distrib,mul_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [ha,hb,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
  abel

variable [CharZero k]

theorem unique {a b : ℕ → R} {L M : R}
    (ha : ∀ n, slope k a n = L*a n - a n*M)
    (hb : ∀ n, slope k b n = L*b n - b n*M)
    (h : a 0 = b 0) : a = b := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : slope k a n = slope k b n := by rw [ha,hb,ih]
    have nz : (n:k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (smul_right_injective _ nz) e

theorem zero_solution {a : ℕ → R} {L M : R}
    (ha : ∀ n, slope k a n = L*a n - a n*M)
    (h : a 0 = 0) : ∀ n, a n = 0 := by
  have e : a = fun _ => 0 := unique k ha (by intro n; simp [slope]) h
  intro n
  rw [e]

theorem square {a : ℕ → R} {L : R} (ha : ∀ n, slope k a n = L*a n - a n*L)
    (h : a 0 * a 0 = 0) : ∀ n, star a a n = 0 :=
  zero_solution k (connection k ha ha) ((star_zero a a).trans h)

def ex (L : R) (n : ℕ) := (n.factorial:k)⁻¹ • L^n

omit [CharZero k] in
theorem ex_zero (L : R) : ex k L 0 = 1 := by simp [ex]

theorem ex_step (L : R) (n : ℕ) : slope k (ex k L) n = L*ex k L n := by
  have nz : (n:k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [slope,ex,ex,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ',
    mul_smul_comm,smul_smul,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ nz,mul_one]

theorem intertwine {a : ℕ → R} {L : R}
    (ha : ∀ n, slope k a n = L*a n - a n*L) (n : ℕ) :
    star a (ex k L) n = ex k L n * a 0 := by
  have h : ∀ i, slope k (ex k L) i = L*ex k L i - ex k L i * 0 := by
    intro i; rw [ex_step,mul_zero,sub_zero]
  have e : star a (ex k L) = fun i => ex k L i * a 0 := by
    refine unique k (connection k ha h) ?_ ?_
    · intro i
      change ((i:k)+1) • (ex k L (i+1)*a 0) = L*(ex k L i * a 0) - (ex k L i * a 0)*0
      rw [← smul_mul_assoc,← mul_assoc,mul_zero,sub_zero]
      exact congrArg (· * a 0) (ex_step k L i)
    · rw [star_zero,ex_zero,mul_one,one_mul]
  exact congrFun e n

#print axioms leibniz
#print axioms connection
#print axioms square
#print axioms intertwine
end HigherReconstruction.OddRoof.Taylor.Series
