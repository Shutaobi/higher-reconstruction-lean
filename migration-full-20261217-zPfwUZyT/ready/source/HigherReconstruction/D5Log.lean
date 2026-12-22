import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Contact logarithms on rings with zero-divisors

For the last step of §8 (`d5:allchanges`, lines 4250–4268).
A usual root-counting argument over a field is insufficient here:
the weighted jet ring has zero-divisors. Distinct nonnegative integers
differ by a *unit* over a characteristic-zero field. This is enough.
-/

noncomputable section
namespace HigherReconstruction.D5Log
open Polynomial

variable (K : Type*) [Field K] [CharZero K]
variable {A : Type*} [CommRing A] [Algebra K A]

include K in
theorem vanish_tail (p : A[X]) (m : ℕ)
    (hp : ∀ n : ℕ, m ≤ n → p.eval (n : A) = 0) : p = 0 := by
  by_cases hs : Subsingleton A
  · haveI := hs
    exact Subsingleton.elim _ _
  haveI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (m : A) from hp m le_rfl)
  by_cases hz : q = 0
  · simpa [hz] using hq
  have hl : q.natDegree < p.natDegree := by
    rw [hq, (monic_X_sub_C _).natDegree_mul' hz, natDegree_X_sub_C]
    omega
  have hqz : ∀ n : ℕ, m+1 ≤ n → q.eval (n : A) = 0 := by
    intro n hn
    have hu : IsUnit ((n : A) - (m : A)) := by
      have hne : (n : K) ≠ (m : K) := by
        intro eq; have := Nat.cast_injective (R := K) eq; omega
      simpa only [map_sub, map_natCast] using
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap K A)
    have he := hp n (by omega)
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at he
    exact hu.mul_right_eq_zero.mp he
  exact (hz (vanish_tail q (m+1) hqz)).elim
termination_by p.natDegree

include K in
theorem agree_nat (p q : A[X]) (h : ∀ n : ℕ, p.eval (n : A) = q.eval (n : A)) :
    p = q := by
  apply sub_eq_zero.mp
  exact vanish_tail K (p-q) 0 (by intro n _; rw [eval_sub, h, sub_self])

/-- s ↦ s(s−1)…(s−i+1)/i! over A. -/
def bin : ℕ → A[X]
  | 0 => 1
  | i+1 => bin i * (X-C (i : A)) * C (algebraMap K A (((i+1 : ℕ) : K)⁻¹))

theorem eval_bin (m i : ℕ) :
    (bin K i : A[X]).eval (m : A) = (m.choose i : A) := by
  induction i with
  | zero => simp [bin]
  | succ i ih =>
    rw [bin, eval_mul, eval_mul, ih, eval_sub, eval_X, eval_C, eval_C]
    by_cases h : i ≤ m
    · have hi : ((i+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.choose_succ_right_eq,
        Nat.cast_mul, mul_assoc, ← map_natCast (algebraMap K A) (i+1),
        ← map_mul, mul_inv_cancel₀ hi, map_one, mul_one]
    · rw [Nat.choose_eq_zero_of_lt (show m < i from by omega),
        Nat.choose_eq_zero_of_lt (show m < i+1 from by omega)]
      simp

variable {K}

def interpolant (g : Module.End K A) (r : ℕ) (a : A) : A[X] :=
  ∑ i ∈ Finset.range r, bin K i * C (((g-1)^i) a)

theorem eval_interpolant (g : Module.End K A) (r : ℕ)
    (hn : (g-1)^r = 0) (m : ℕ) (a : A) :
    (interpolant g r a).eval (m : A) = (g^m) a := by
  rw [interpolant, eval_finset_sum]
  simp only [eval_mul, eval_bin, eval_C]
  have he : g^m = ∑ i ∈ Finset.range (m+1), (g-1)^i * ↑(m.choose i) := by
    simpa only [sub_add_cancel, one_pow, mul_one] using (Commute.one_right (g-1)).add_pow m
  rw [he, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
  simp only [nsmul_eq_mul]
  rcases le_total r (m+1) with h|h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    rw [pow_eq_zero_of_le (show r ≤ i from by simpa using hi) hn]
    simp
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    have hi' : m+1 ≤ i := by simpa using hi
    rw [Nat.choose_eq_zero_of_lt (show m < i from by omega)]
    simp


/-- Contact operator fixing the associated graded, after truncation.
The exponent bound r is arbitrary here. -/
structure Contact (g : Module.End K A) (r : ℕ) : Prop where
  unit : IsUnit (g 1)
  prod : ∀ a b, g (a*b) * g 1 = g a * g b
  nil : (g-1)^r = 0

namespace Contact
variable {g : Module.End K A} {r : ℕ} (h : Contact g r)

omit [CharZero K] in
include h in
theorem pow_prod (n : ℕ) (a b : A) :
    (g^n) (a*b) * (g^n) 1 = (g^n) a * (g^n) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    simp only [Module.End.mul_apply]
    apply h.unit.mul_right_cancel
    rw [← h.prod, ih, h.prod]

include h in
theorem poly_prod (a b : A) :
    interpolant g r (a*b) * interpolant g r 1 =
      interpolant g r a * interpolant g r b := by
  apply agree_nat K
  intro n
  simp only [eval_mul, eval_interpolant g r h.nil]
  exact h.pow_prod n a b

include h in
theorem poly_add (a b : A) :
    interpolant g r (a+b) = interpolant g r a + interpolant g r b := by
  apply agree_nat K
  intro n
  simp only [eval_add, eval_interpolant g r h.nil, map_add]

include h in
theorem poly_smul (k : K) (a : A) :
    interpolant g r (k • a) = C (algebraMap K A k) * interpolant g r a := by
  apply agree_nat K
  intro n
  simp only [eval_mul, eval_C, eval_interpolant g r h.nil, map_smul]
  rw [Algebra.smul_def]

include h in
theorem poly_zero (a : A) : (interpolant g r a).eval 0 = a := by
  simpa using eval_interpolant g r h.nil 0 a

/-- The derivative at s = 0 of the interpolated iterates gˢ. -/
def logOp (g : Module.End K A) (r : ℕ) (a : A) :=
  (derivative (interpolant g r a)).eval 0

include h in
theorem log_prod (a b : A) :
    logOp g r (a*b) + (a*b) * logOp g r 1 =
      logOp g r a * b + a * logOp g r b := by
  have he := congrArg (fun p : A[X] => (derivative p).eval 0) (h.poly_prod a b)
  simpa only [logOp, derivative_mul, eval_add, eval_mul, h.poly_zero, mul_one] using he

include h in
theorem log_add (a b : A) : logOp g r (a+b) = logOp g r a + logOp g r b := by
  rw [logOp, h.poly_add, derivative_add, eval_add]; rfl

include h in
theorem log_smul (k : K) (a : A) :
    logOp g r (k • a) = algebraMap K A k * logOp g r a := by
  rw [logOp, h.poly_smul, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_mul, eval_C]; rfl

include h in
theorem log_affine {a b : A} (ha : g a = a+b) (hb : g b = b) :
    logOp g r a = b := by
  have hi : interpolant g r a = C a + X * C b := by
    apply agree_nat K
    intro n
    rw [eval_interpolant g r h.nil, eval_add, eval_mul, eval_C, eval_X, eval_C]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, ha, ← nsmul_eq_mul, map_nsmul,
        hb, nsmul_eq_mul, Nat.cast_succ]
      ring
  rw [logOp, hi, derivative_add, derivative_mul, derivative_X, derivative_C,
    derivative_C, one_mul, mul_zero, zero_add, add_zero, eval_C]

/-- Removing the scalar summand gives a genuine derivation. -/
def D (g : Module.End K A) (r : ℕ) (a : A) := logOp g r a - a * logOp g r 1

include h in
theorem D_add (a b : A) : D g r (a+b) = D g r a + D g r b := by
  unfold D
  rw [h.log_add]; ring

include h in
theorem D_mul (a b : A) : D g r (a*b) = D g r a * b + a * D g r b := by
  have he := h.log_prod a b
  unfold D
  rw [show logOp g r (a*b) = logOp g r a * b + a * logOp g r b - a*b*logOp g r 1
    from eq_sub_of_add_eq he]
  ring

include h in
theorem D_algebraMap (k : K) : D g r (algebraMap K A k) = 0 := by
  have hi := h.log_smul k 1
  rw [Algebra.smul_def, mul_one] at hi
  rw [D, hi, sub_self]


include h in
/-- A quadratic orbit; formulated without division in A. -/
theorem log_quadratic {a b c : A} (ha : g a = a+b) (hb : g b = b+c) (hc : g c = c) :
    logOp g r a + logOp g r a = b+b-c := by
  have hi : interpolant g r (a+a) =
      C (a+a) + X * C (b+b) + (X*X-X) * C c := by
    apply agree_nat K
    intro n
    simp only [eval_interpolant g r h.nil, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    induction n with
    | zero => simp
    | succ n ih =>
      have hg (j : ℕ) (k : A) : g ((j : A) * k) = ↑j * g k := by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [sub_mul, mul_assoc, map_add, map_sub, hg, ha, hb, hc, Nat.cast_succ]
      ring
  rw [← h.log_add, logOp, hi]
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

end Contact
end HigherReconstruction.D5Log

