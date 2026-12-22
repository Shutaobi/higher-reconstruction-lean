import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-! A finite weighted two-term recurrence in a fixed two-generator
submodule. The two recurrence coefficients have genuine preimages
under the specified scalar homomorphism. No closure or completion
of the submodule is used. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

private theorem weightedPowersRecurrence (A B x y : S) (n : ℕ) :
    x * A ^ (n + 2) + y * B ^ (n + 2) =
      (A + B) * (x * A ^ (n + 1) + y * B ^ (n + 1)) -
        (A * B) * (x * A ^ n + y * B ^ n) := by
  simp only [pow_succ]
  ring

theorem exactTwoGenerator_weightedPowers
    (f : R →+* S) (w q : R) (A B : S)
    (sumRead : f w = A + B) (prodRead : f q = A * B)
    (x y g h : S)
    (base0 : ∃ l r : R, x + y = f l * g + f r * h)
    (base1 : ∃ l r : R, x * A + y * B = f l * g + f r * h) :
    ∀ n : ℕ, ∃ l r : R, x * A ^ n + y * B ^ n = f l * g + f r * h := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa only [pow_zero, mul_one] using base0
    rcases n with _ | n
    · simpa only [pow_one] using base1
    obtain ⟨l₁, r₁, h₁⟩ := ih (n + 1) (Nat.lt_succ_self (n + 1))
    obtain ⟨l₀, r₀, h₀⟩ := ih n (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)))
    refine ⟨w * l₁ - q * l₀, w * r₁ - q * r₀, ?_⟩
    rw [weightedPowersRecurrence A B x y n]
    simp only [h₁, h₀, map_sub, map_mul, sumRead, prodRead]
    ring

#print axioms exactTwoGenerator_weightedPowers
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
