import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.FinCases

/-! Coefficient-level splitting for the two nilpotent overlap arms
of the original D5 scheme fibre. The comparison with those affine
overlaps is separate. The common middle chart has a single constant:
the two polynomial branches cannot be assigned constants independently. -/
namespace HigherReconstruction.D5Contact.HROriginalKMClosedNilCech
universe u
variable {R : Type u} [AddCommGroup R]

def leftNilDifferential (outer middle : ℕ → R) : ℤ → R
  | .ofNat 0 => middle 0 - outer 0
  | .ofNat (n + 1) => middle (n + 1)
  | .negSucc n => -outer (n + 1)

def rightNilDifferential (middle outer : ℕ → R) : ℤ → R
  | .ofNat n => -middle n
  | .negSucc n => outer n

def nilMiddleRight (β : ℤ → R) (n : ℕ) : R := -β (.ofNat n)

def nilMiddleLeft (α β : ℤ → R) : ℕ → R
  | 0 => nilMiddleRight β 0
  | n + 1 => α (.ofNat (n + 1))

def nilOuterLeft (α β : ℤ → R) : ℕ → R
  | 0 => nilMiddleRight β 0 - α 0
  | n + 1 => -α (.negSucc n)

def nilOuterRight (β : ℤ → R) (n : ℕ) : R := β (.negSucc n)

theorem nilCech_middle_constant (α β : ℤ → R) :
    nilMiddleLeft α β 0 = nilMiddleRight β 0 := rfl

theorem nilCech_left (α β : ℤ → R) :
    leftNilDifferential (nilOuterLeft α β) (nilMiddleLeft α β) = α := by
  funext j
  cases j with
  | ofNat n =>
    cases n with
    | zero =>
      change nilMiddleRight β 0 - (nilMiddleRight β 0 - α 0) = α 0
      exact sub_sub_cancel _ _
    | succ n => rfl
  | negSucc n => exact neg_neg _

theorem nilCech_right (β : ℤ → R) :
    rightNilDifferential (nilMiddleRight β) (nilOuterRight β) = β := by
  funext j
  cases j with
  | ofNat n => exact neg_neg _
  | negSucc n => rfl

def LaurentCoefficientBound (α : ℤ → R) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → α (.ofNat n) = 0 ∧ α (.negSucc n) = 0

/-- The splitting really preserves polynomial, not merely formal Laurent,
support. The shift by one is necessary in the negative left half. -/
theorem nilCech_finite_support {α β : ℤ → R} {N : ℕ}
    (ha : LaurentCoefficientBound α N) (hb : LaurentCoefficientBound β N) :
    ∀ n, N + 1 ≤ n →
      nilOuterLeft α β n = 0 ∧ nilMiddleLeft α β n = 0 ∧
        nilMiddleRight β n = 0 ∧ nilOuterRight β n = 0 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have h : N ≤ n := by omega
    have hs : N ≤ n + 1 := by omega
    exact ⟨(neg_eq_zero.mpr (ha n h).2), (ha (n + 1) hs).1,
      (neg_eq_zero.mpr (hb (n + 1) hs).1), (hb (n + 1) hs).2⟩

#print axioms nilCech_middle_constant
#print axioms nilCech_left
#print axioms nilCech_right
#print axioms nilCech_finite_support
end HigherReconstruction.D5Contact.HROriginalKMClosedNilCech
