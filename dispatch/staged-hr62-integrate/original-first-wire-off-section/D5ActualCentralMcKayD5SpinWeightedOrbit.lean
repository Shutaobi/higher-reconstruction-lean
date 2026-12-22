import D5ActualCentralMcKayD5WeightedTwoGeneratorRecurrence

/-! The finite monomial frames of the two signed binary-dihedral
characters. The coordinates a,b are the two original upper variables.
The same recurrence uses w=a⁶+b⁶ and u³=(ab)⁶; the odd frame retains
the exact change of sign under a↦b,b↦−a. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable (f : R →+* S) (u₀ w j : R) (a b : S)
variable (hu : f u₀ = (a * b) ^ 2) (hw : f w = a ^ 6 + b ^ 6)
variable (hj : f j * f j = -1)

local notation "σ" => f j
local notation "Fp" => (a ^ 3 + σ * b ^ 3)
local notation "Fm" => (a ^ 3 - σ * b ^ 3)
local notation "r₀" => (a * b)

include hu hw hj in
theorem spinOrbitEven_weighted :
    ∀ n : ℕ, ∃ l r : R, a ^ 3 * (a ^ 6) ^ n + (σ * b ^ 3) * (b ^ 6) ^ n =
      f l * Fp + f r * (r₀ * Fm) := by
  have hq : f (u₀ ^ 3) = a ^ 6 * b ^ 6 := by
    rw [map_pow, hu]
    ring
  refine exactTwoGenerator_weightedPowers f w (u₀ ^ 3) (a ^ 6) (b ^ 6) hw hq
    (a ^ 3) (σ * b ^ 3) Fp (r₀ * Fm) ?_ ?_
  · exact ⟨1, 0, by simp only [map_one, map_zero, one_mul, zero_mul, add_zero]⟩
  · refine ⟨w, -(j * u₀), ?_⟩
    simp only [map_neg, map_mul, hw, hu]
    calc
      _ = (a ^ 6 + b ^ 6) * Fp + -(σ * r₀ ^ 2) * (r₀ * Fm) -
            (a ^ 3 * b ^ 6) * (σ * σ + 1) := by ring
      _ = _ := by rw [hj]; ring

include hu hw hj in
theorem spinOrbitOdd_weighted :
    ∀ n : ℕ, ∃ l r : R, (r₀ * a ^ 3) * (a ^ 6) ^ n +
        (-(r₀ * (σ * b ^ 3))) * (b ^ 6) ^ n =
      f l * Fp + f r * (r₀ * Fm) := by
  have hq : f (u₀ ^ 3) = a ^ 6 * b ^ 6 := by
    rw [map_pow, hu]
    ring
  refine exactTwoGenerator_weightedPowers f w (u₀ ^ 3) (a ^ 6) (b ^ 6) hw hq
    (r₀ * a ^ 3) (-(r₀ * (σ * b ^ 3))) Fp (r₀ * Fm) ?_ ?_
  · refine ⟨0, 1, ?_⟩
    simp only [map_one, map_zero, one_mul, zero_mul, zero_add]
    ring
  · refine ⟨j * u₀ ^ 2, w, ?_⟩
    simp only [map_mul, map_pow, hw, hu]
    calc
      _ = (σ * (r₀ ^ 2) ^ 2) * Fp + (a ^ 6 + b ^ 6) * (r₀ * Fm) -
            (a ^ 4 * b ^ 7) * (σ * σ + 1) := by ring
      _ = _ := by rw [hj]; ring

#print axioms spinOrbitEven_weighted
#print axioms spinOrbitOdd_weighted
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
