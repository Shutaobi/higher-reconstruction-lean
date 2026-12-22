import D5ActualCentralMcKayD5OriginalInvariantOrbitRecurrence
import D5ActualCentralMcKayD5UpperReflectionSixPair

/-! Finite signed pairs and the undoubled even diagonal lift through
the original marked central substitution. No infinite series of such
lifts is assembled here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (monomial)
universe u
variable (K : Type u) [Field K]
local notation "Q" => OriginalD5DuValRing K
local notation "T" => originalD5UpperOrbitT K
local notation "A" => originalD5UpperOrbitA K
local notation "B" => originalD5UpperOrbitB K

def originalD5CentralOrbitEvenLift (i : K) (m k : ℕ) : Q :=
  originalD5CentralOrbitU K ^ m * originalD5CentralOrbitPlus K i k

def originalD5CentralOrbitOddLift (i : K) (m k : ℕ) : Q :=
  originalD5CentralOrbitU K ^ m * originalD5CentralOrbitMinus K i k

variable [CharZero K] (i : K) (hi : i ^ 2 = -1)
local notation "f" => originalD5DuValMcKayRead K i hi

theorem originalD5CentralOrbitEvenLift_read (m k : ℕ) :
    f (originalD5CentralOrbitEvenLift K i m k) =
      monomial (originalD5UpperSixLeftExponent (2 * m) k) (1 : K) +
        (-1 : K) ^ (2 * m) • monomial (originalD5UpperSixRightExponent (2 * m) k) (1 : K) := by
  have hsign : (-1 : K) ^ (2 * m) = 1 :=
    (show Even (2 * m) from ⟨m, two_mul m⟩).neg_one_pow
  calc
    _ = (T ^ 2) ^ m * (A ^ k + B ^ k) := by
      rw [originalD5CentralOrbitEvenLift, map_mul, map_pow, originalD5CentralOrbitU_read K i hi,
        originalD5CentralOrbitPlus_read K i hi]
    _ = T ^ (2 * m) * A ^ k + (-1 : K) ^ (2 * m) • (T ^ (2 * m) * B ^ k) := by
      rw [hsign, one_smul, pow_mul T 2 m, mul_add]
    _ = _ := by rw [originalD5UpperSixLeft_monomial K, originalD5UpperSixRight_monomial K]

theorem originalD5CentralOrbitOddLift_read (m k : ℕ) :
    f (originalD5CentralOrbitOddLift K i m k) =
      monomial (originalD5UpperSixLeftExponent (2 * m + 1) k) (1 : K) +
        (-1 : K) ^ (2 * m + 1) • monomial (originalD5UpperSixRightExponent (2 * m + 1) k) (1 : K) := by
  have hsign : (-1 : K) ^ (2 * m + 1) = -1 :=
    (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow
  calc
    _ = (T ^ 2) ^ m * (T * (A ^ k - B ^ k)) := by
      rw [originalD5CentralOrbitOddLift, map_mul, map_pow, originalD5CentralOrbitU_read K i hi,
        originalD5CentralOrbitMinus_read K i hi]
    _ = T ^ (2 * m + 1) * A ^ k + (-1 : K) ^ (2 * m + 1) • (T ^ (2 * m + 1) * B ^ k) := by
      rw [hsign, neg_one_smul, pow_succ T (2 * m), pow_mul T 2 m]
      ring
    _ = _ := by rw [originalD5UpperSixLeft_monomial K, originalD5UpperSixRight_monomial K]

theorem originalD5CentralOrbitEvenDiagonal_read (m : ℕ) :
    f (originalD5CentralOrbitU K ^ m) = monomial (originalD5UpperSixLeftExponent (2 * m) 0) (1 : K) := by
  rw [map_pow, originalD5CentralOrbitU_read K i hi, originalD5UpperSixLeft_monomial K,
    pow_zero, mul_one, pow_mul]

theorem originalD5CentralOrbit_pairLift (n k : ℕ) :
    ∃ a : Q, f a =
      monomial (originalD5UpperSixLeftExponent n k) (1 : K) +
        (-1 : K) ^ n • monomial (originalD5UpperSixRightExponent n k) (1 : K) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h : n = 2 * m := hm.trans (two_mul m).symm
    rw [h]
    exact ⟨_, originalD5CentralOrbitEvenLift_read K i hi m k⟩
  · rw [hm]
    exact ⟨_, originalD5CentralOrbitOddLift_read K i hi m k⟩

#print axioms originalD5CentralOrbitEvenLift_read
#print axioms originalD5CentralOrbitOddLift_read
#print axioms originalD5CentralOrbitEvenDiagonal_read
#print axioms originalD5CentralOrbit_pairLift
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
