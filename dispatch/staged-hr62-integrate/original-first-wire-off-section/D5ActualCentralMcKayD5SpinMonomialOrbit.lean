import D5ActualCentralMcKayD5SpinWeightedOrbit

/-! Undo the two even/odd recurrence normalizations at all monomial
exponents. These are the finite eigen-orbit terms (gap 3 modulo 6)
read by the same two generators. -/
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
theorem spinOrbitEven_generated (m n : ℕ) :
    ∃ l r : R, r₀ ^ (2 * m) * (a ^ (6 * n + 3) + σ * b ^ (6 * n + 3)) =
      f l * Fp + f r * (r₀ * Fm) := by
  obtain ⟨l, r, h⟩ := spinOrbitEven_weighted f u₀ w j a b hu hw hj n
  refine ⟨u₀ ^ m * l, u₀ ^ m * r, ?_⟩
  calc
    _ = f (u₀ ^ m) * (a ^ 3 * (a ^ 6) ^ n + (σ * b ^ 3) * (b ^ 6) ^ n) := by
      rw [map_pow, hu, pow_mul r₀ 2 m, pow_add a (6 * n) 3, pow_mul a 6 n,
        pow_add b (6 * n) 3, pow_mul b 6 n]
      ring
    _ = _ := by rw [h, map_mul, map_mul]; ring

include hu hw hj in
theorem spinOrbitOdd_generated (m n : ℕ) :
    ∃ l r : R, r₀ ^ (2 * m + 1) * (a ^ (6 * n + 3) - σ * b ^ (6 * n + 3)) =
      f l * Fp + f r * (r₀ * Fm) := by
  obtain ⟨l, r, h⟩ := spinOrbitOdd_weighted f u₀ w j a b hu hw hj n
  refine ⟨u₀ ^ m * l, u₀ ^ m * r, ?_⟩
  calc
    _ = f (u₀ ^ m) * ((r₀ * a ^ 3) * (a ^ 6) ^ n +
        (-(r₀ * (σ * b ^ 3))) * (b ^ 6) ^ n) := by
      rw [map_pow, hu, pow_succ r₀ (2 * m), pow_mul r₀ 2 m,
        pow_add a (6 * n) 3, pow_mul a 6 n,
        pow_add b (6 * n) 3, pow_mul b 6 n]
      ring
    _ = _ := by rw [h, map_mul, map_mul]; ring

#print axioms spinOrbitEven_generated
#print axioms spinOrbitOdd_generated
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
