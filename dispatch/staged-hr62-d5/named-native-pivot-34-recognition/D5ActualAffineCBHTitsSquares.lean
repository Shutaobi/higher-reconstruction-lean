import D5ActualOriginalKMExtendedMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact affine D₅ Tits form for the same unsigned graph
underlying the original six signed matrix moments. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

def actualAffineD5Delta : Option (Fin 5) → ℤ
  | none => 1
  | some j => (Simples.θ j : ℤ)

def actualAffineD5Tits (d : Option (Fin 5) → ℤ) : ℤ :=
  d none ^ 2 + d (some 0) ^ 2 + d (some 1) ^ 2 + d (some 2) ^ 2 +
      d (some 3) ^ 2 + d (some 4) ^ 2 -
    (d none * d (some 1) + d (some 0) * d (some 1) + d (some 1) * d (some 2) +
      d (some 2) * d (some 3) + d (some 2) * d (some 4))

theorem actualAffineD5Tits_squares (d : Option (Fin 5) → ℤ) :
    4 * actualAffineD5Tits d =
      (2 * d none - d (some 1)) ^ 2 + (2 * d (some 0) - d (some 1)) ^ 2 +
      (2 * d (some 3) - d (some 2)) ^ 2 + (2 * d (some 4) - d (some 2)) ^ 2 +
      2 * (d (some 1) - d (some 2)) ^ 2 := by
  unfold actualAffineD5Tits
  ring

theorem actualAffineD5Tits_nonnegative (d : Option (Fin 5) → ℤ) : 0 ≤ actualAffineD5Tits d := by
  nlinarith only [actualAffineD5Tits_squares d,
    sq_nonneg (2 * d none - d (some 1)), sq_nonneg (2 * d (some 0) - d (some 1)),
    sq_nonneg (2 * d (some 3) - d (some 2)), sq_nonneg (2 * d (some 4) - d (some 2)),
    sq_nonneg (d (some 1) - d (some 2))]

theorem actualAffineD5Tits_zero_scale (d : Option (Fin 5) → ℤ) (h : actualAffineD5Tits d = 0) :
    d = (fun v => d none * actualAffineD5Delta v) := by
  have he := actualAffineD5Tits_squares d
  rw [h, mul_zero] at he
  have t₀ := sq_nonneg (2 * d none - d (some 1))
  have t₁ := sq_nonneg (2 * d (some 0) - d (some 1))
  have t₂ := sq_nonneg (2 * d (some 3) - d (some 2))
  have t₃ := sq_nonneg (2 * d (some 4) - d (some 2))
  have t₄ := sq_nonneg (d (some 1) - d (some 2))
  have h₀ : 2 * d none - d (some 1) = 0 := sq_eq_zero_iff.mp (by nlinarith only [he, t₀, t₁, t₂, t₃, t₄])
  have h₁ : 2 * d (some 0) - d (some 1) = 0 := sq_eq_zero_iff.mp (by nlinarith only [he, t₀, t₁, t₂, t₃, t₄])
  have h₂ : 2 * d (some 3) - d (some 2) = 0 := sq_eq_zero_iff.mp (by nlinarith only [he, t₀, t₁, t₂, t₃, t₄])
  have h₃ : 2 * d (some 4) - d (some 2) = 0 := sq_eq_zero_iff.mp (by nlinarith only [he, t₀, t₁, t₂, t₃, t₄])
  have h₄ : d (some 1) - d (some 2) = 0 := sq_eq_zero_iff.mp (by nlinarith only [he, t₀, t₁, t₂, t₃, t₄])
  funext v
  rcases v with _ | j
  · simp [actualAffineD5Delta]
  · fin_cases j
    all_goals
      norm_num [actualAffineD5Delta, Simples.θ]
      omega

theorem actualAffineD5Tits_proper_positive (d : Option (Fin 5) → ℤ)
    (hbelow : ∀ j, 0 ≤ d j ∧ d j ≤ actualAffineD5Delta j)
    (hnonzero : d ≠ (fun _ => 0)) (hproper : d ≠ actualAffineD5Delta) :
    1 ≤ actualAffineD5Tits d := by
  have hq := actualAffineD5Tits_nonnegative d
  have hz : actualAffineD5Tits d ≠ 0 := by
    intro h
    have hd := actualAffineD5Tits_zero_scale d h
    have h0 : 0 ≤ d none ∧ d none ≤ 1 := hbelow none
    have hn : d none = 0 ∨ d none = 1 := by omega
    rcases hn with h₀ | h₁
    · apply hnonzero
      simpa only [h₀, zero_mul] using hd
    · apply hproper
      simpa only [h₁, one_mul] using hd
  omega

theorem actualAffineD5Tits_delta_eq_zero : actualAffineD5Tits actualAffineD5Delta = 0 := by decide

#print axioms actualAffineD5Tits_delta_eq_zero
#print axioms actualAffineD5Tits_squares
#print axioms actualAffineD5Tits_zero_scale
#print axioms actualAffineD5Tits_proper_positive
end AffinePresentation
