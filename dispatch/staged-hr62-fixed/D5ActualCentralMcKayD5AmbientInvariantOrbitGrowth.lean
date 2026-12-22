import D5ActualCentralMcKayD5AmbientInvariantOrbitWeights

/-! Weighted order bounds for the same finite ambient representatives.
The even and odd representatives have bounds equal to their respective
upper monomial total degrees. No limit or range is taken. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open ENat
universe u
variable (K : Type u) [Field K]
local notation "R" => Chart.Ring3 K
local notation "ord" => originalD5AmbientOrbitOrder K

private theorem originalD5AmbientOrbitOrder_mul {a b : R} (m n : ℕ)
    (ha : (m : ℕ∞) ≤ ord a) (hb : (n : ℕ∞) ≤ ord b) :
    ((m + n : ℕ) : ℕ∞) ≤ ord (a * b) := by
  rw [ENat.coe_add]
  exact (add_le_add ha hb).trans (MvPowerSeries.le_weightedOrder_mul originalD5AmbientOrbitWeight)

private theorem originalD5AmbientOrbitRecur_weight (i : K) (a₀ a₁ : R) (b : ℕ)
    (h₀ : (b : ℕ∞) ≤ ord a₀) (h₁ : ((6 + b : ℕ) : ℕ∞) ≤ ord a₁) :
    ∀ k : ℕ, ((6 * k + b : ℕ) : ℕ∞) ≤ ord (originalD5AmbientOrbitRecur K i a₀ a₁ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · change ((6 * 0 + b : ℕ) : ℕ∞) ≤ ord a₀
      simpa only [Nat.mul_zero, Nat.zero_add] using h₀
    rcases k with _ | k
    · change ((6 * 1 + b : ℕ) : ℕ∞) ≤ ord a₁
      simpa only [Nat.mul_one] using h₁
    have hn := ih (k + 1) (Nat.lt_succ_self (k + 1))
    have hp := ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))
    rw [originalD5AmbientOrbitRecur_step K, sub_eq_add_neg]
    refine (le_min ?_ ?_).trans (MvPowerSeries.min_weightedOrder_le_add originalD5AmbientOrbitWeight)
    · rw [show 6 * (k + 2) + b = 6 + (6 * (k + 1) + b) by omega]
      exact originalD5AmbientOrbitOrder_mul K 6 (6 * (k + 1) + b)
        (originalD5AmbientOrbitSum_weight K i) hn
    · rw [MvPowerSeries.weightedOrder_neg, show 6 * (k + 2) + b = 12 + (6 * k + b) by omega]
      exact originalD5AmbientOrbitOrder_mul K 12 (6 * k + b)
        (originalD5AmbientOrbitU_pow_weight K 3) hp

theorem originalD5AmbientOrbitPlus_weight (i : K) (k : ℕ) :
    ((6 * k : ℕ) : ℕ∞) ≤ ord (originalD5AmbientOrbitPlus K i k) := by
  simpa only [originalD5AmbientOrbitPlus, Nat.add_zero] using
    (originalD5AmbientOrbitRecur_weight K i 2 (originalD5AmbientOrbitSum K i) 0
      (zero_le _) (originalD5AmbientOrbitSum_weight K i) k)

theorem originalD5AmbientOrbitMinus_weight (i : K) (k : ℕ) :
    ((6 * k + 2 : ℕ) : ℕ∞) ≤ ord (originalD5AmbientOrbitMinus K i k) :=
  originalD5AmbientOrbitRecur_weight K i 0 (originalD5AmbientOrbitDiff K) 2
    (by simp) (originalD5AmbientOrbitDiff_weight K) k

theorem originalD5AmbientOrbitEvenLift_weight (i : K) (m k : ℕ) :
    ((4 * m + 6 * k : ℕ) : ℕ∞) ≤ ord (originalD5AmbientOrbitEvenLift K i m k) :=
  originalD5AmbientOrbitOrder_mul K (4 * m) (6 * k)
    (originalD5AmbientOrbitU_pow_weight K m) (originalD5AmbientOrbitPlus_weight K i k)

theorem originalD5AmbientOrbitOddLift_weight (i : K) (m k : ℕ) :
    ((4 * m + 6 * k + 2 : ℕ) : ℕ∞) ≤ ord (originalD5AmbientOrbitOddLift K i m k) := by
  rw [Nat.add_assoc]
  exact originalD5AmbientOrbitOrder_mul K (4 * m) (6 * k + 2)
    (originalD5AmbientOrbitU_pow_weight K m) (originalD5AmbientOrbitMinus_weight K i k)

#print axioms originalD5AmbientOrbitPlus_weight
#print axioms originalD5AmbientOrbitMinus_weight
#print axioms originalD5AmbientOrbitEvenLift_weight
#print axioms originalD5AmbientOrbitOddLift_weight
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
