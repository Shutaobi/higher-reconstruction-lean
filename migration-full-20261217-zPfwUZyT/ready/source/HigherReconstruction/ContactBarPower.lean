import HigherReconstruction.ContactBarBinomial

/-! Evaluate the finite polynomial path at all natural times when the
bar automorphism minus 1 is only locally nilpotent, not globally. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Finset Polynomial

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def pathAt (N : Module.End k V) (q : ℕ) (t : k) : Module.End k V :=
  ∑ i ∈ range (q+1), (binomial k i).eval t • N^i

theorem expand_power (N : Module.End k V) (m : ℕ) :
    (1+N)^m = pathAt N m (m:k) := by
  symm
  unfold pathAt
  rw [add_comm (1 : Module.End k V) N, (Commute.one_right N).add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [binomial_eval_nat, one_pow, mul_one, Nat.cast_smul_eq_nsmul]
  ext x
  simp [Module.End.mul_apply, Module.End.natCast_apply]

theorem path_nat_local (N : Module.End k V) (q m : ℕ) (x : V)
    (h : ∀ i, q < i → (N^i) x = 0) :
    pathAt N q (m:k) x = ((1+N)^m) x := by
  rw [expand_power N m]
  simp only [pathAt, LinearMap.sum_apply, LinearMap.smul_apply, binomial_eval_nat]
  let f := fun i => (m.choose i : k) • (N^i) x
  change ∑ i ∈ range (q+1), f i = ∑ i ∈ range (m+1), f i
  rcases le_total q m with hqm | hmq
  · apply Finset.sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    simp [f,h i (by omega)]
  · symm
    apply Finset.sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    simp [f,Nat.choose_eq_zero_of_lt (show m < i by omega)]

def logAt (N : Module.End k V) (q : ℕ) : Module.End k V :=
  ∑ i ∈ range (q+1), (binomial k i).derivative.eval 0 • N^i

theorem path_zero (N : Module.End k V) (q : ℕ) : pathAt N q 0 = 1 := by
  unfold pathAt
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [binomial_at_zero]
  · intro i _ hi
    simp [binomial_at_zero,hi]

theorem log_explicit (N : Module.End k V) (q : ℕ) :
    logAt N q = ∑ i ∈ range q, ((-1:k)^i / ((i+1:ℕ):k)) • N^(i+1) := by
  unfold logAt
  rw [Finset.sum_range_succ']
  simp [binomial_deriv_at_zero_zero, binomial_deriv_at_zero_succ]

#print axioms path_nat_local
#print axioms log_explicit
end HigherReconstruction.ContactFormal.BarLog
