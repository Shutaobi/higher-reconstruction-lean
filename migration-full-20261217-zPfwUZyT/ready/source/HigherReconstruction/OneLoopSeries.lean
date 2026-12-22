import HigherReconstruction.MoserJacobian

/-!
# §7.6. The one-loop case: a coordinate model of k[[y]]

Coefficients are indexed by ℕ. Multiplication is the ordinary Cauchy product.
We use neither power-series Noetherianity nor continuity of algebra maps.
-/

noncomputable section
namespace HigherReconstruction.Moser.OneLoop

open Finset
variable {k : Type*} [Field k]

def unit (k : Type*) [Field k] : ℕ → k := Pi.single 0 1
def Y (k : Type*) [Field k] : ℕ → k := Pi.single 1 1
def prod (f g : ℕ → k) : ℕ → k :=
  fun d => ∑ ij ∈ antidiagonal d, f ij.1 * g ij.2

@[simp] theorem unit_zero : unit k 0 = 1 := by simp [unit]
@[simp] theorem unit_succ (n : ℕ) : unit k (n+1) = 0 := by simp [unit]
@[simp] theorem Y_zero : Y k 0 = 0 := by simp [Y]
@[simp] theorem Y_one : Y k 1 = 1 := by simp [Y]

@[simp] theorem prod_zero (f g : ℕ → k) : prod f g 0 = f 0 * g 0 := by
  simp [prod]

@[simp] theorem zero_left (g : ℕ → k) : prod 0 g = 0 := by
  funext n
  simp [prod]

@[simp] theorem unit_left (g : ℕ → k) : prod (unit k) g = g := by
  funext n
  unfold prod
  rw [sum_eq_single_of_mem (0,n) (mem_antidiagonal.mpr (Nat.zero_add n))]
  · simp
  · intro ij hij hne
    have he := mem_antidiagonal.mp hij
    have hi : ij.1 ≠ 0 := fun e => hne (Prod.ext e (by omega))
    simp [unit, hi]

@[simp] theorem Y_shift (g : ℕ → k) (n : ℕ) : prod (Y k) g (n+1) = g n := by
  unfold prod
  rw [sum_eq_single_of_mem (1,n) (mem_antidiagonal.mpr (Nat.add_comm 1 n))]
  · simp
  · intro ij hij hne
    have he := mem_antidiagonal.mp hij
    have hi : ij.1 ≠ 1 := fun e => hne (Prod.ext e (by omega))
    simp [Y, hi]

def tail (f : ℕ → k) : ℕ → k := fun n => f (n+1)

theorem split_tail (f : ℕ → k) : f = f 0 • unit k + prod (Y k) (tail f) := by
  funext n
  cases n with
  | zero => simp
  | succ n => simp [tail]

theorem geometric (a : k) : prod (unit k - a • Y k) (fun n => a ^ n) = unit k := by
  have distrib (f g h : ℕ → k) : prod (f - a • g) h = prod f h - a • prod g h := by
    funext n
    simp only [prod, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
      sum_sub_distrib, Finset.mul_sum]
  rw [distrib, unit_left]
  funext n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ, mul_comm]

theorem first_nonzero {f : ℕ → k} (hf : f ≠ 0) :
    ∃ n, f n ≠ 0 ∧ ∀ m < n, f m = 0 := by
  classical
  have h : ∃ n, f n ≠ 0 := by
    by_contra! h0
    exact hf (funext h0)
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => not_ne_iff.mp (Nat.find_min h hm)⟩

/-- The first nonzero coefficient of a product cannot cancel. -/
theorem cancel_series {f g : ℕ → k} (hf : f ≠ 0) (hfg : prod f g = 0) : g = 0 := by
  by_contra hg
  obtain ⟨a, ha, ha'⟩ := first_nonzero hf
  obtain ⟨b, hb, hb'⟩ := first_nonzero hg
  have h := congrFun hfg (a + b)
  unfold prod at h
  rw [sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)] at h
  · exact mul_ne_zero ha hb h
  · intro ij hij hne
    have h₁ := mem_antidiagonal.mp hij
    by_cases h₂ : ij.1 < a
    · rw [ha' _ h₂, zero_mul]
    · have h₃ : ij.2 < b := by
        by_contra e
        exact hne (Prod.ext (by omega) (by omega))
      rw [hb' _ h₃, mul_zero]

#print axioms geometric
#print axioms cancel_series
#print axioms split_tail

end HigherReconstruction.Moser.OneLoop

