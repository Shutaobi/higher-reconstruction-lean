import D5ActualCentralMcKayD5AmbientOrbitCutoff
import D5ActualCentralMcKayD5AmbientInvariantOrbitGrowth

/-! A single actual scaled cutoff term contributes zero below its
orbit weight. No sum or topology appears in this estimate. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open ENat
universe u
variable (K : Type u) [Field K]
local notation "R" => Chart.Ring3 K
local notation "ord" => originalD5AmbientOrbitOrder K
local notation "W" => originalD5AmbientOrbitWeight

theorem originalD5AmbientOrbitPairRepresentative_weight (i : K) (n k : ℕ) :
    ((2 * n + 6 * k : ℕ) : ℕ∞) ≤
      ord (originalD5AmbientOrbitPairRepresentative K i n k) := by
  unfold originalD5AmbientOrbitPairRepresentative
  split_ifs with h
  · rw [show 2 * n + 6 * k = 4 * (n / 2) + 6 * k by omega]
    exact originalD5AmbientOrbitEvenLift_weight K i (n / 2) k
  · rw [show 2 * n + 6 * k = 4 * (n / 2) + 6 * k + 2 by omega]
    exact originalD5AmbientOrbitOddLift_weight K i (n / 2) k

private theorem originalD5AmbientOrbitScale_coeff_zero (e : Chart.Axis →₀ ℕ)
    (a : K) (b : R) (N : ℕ) (hw : Finsupp.weight W e < N) (hb : (N : ℕ∞) ≤ ord b) :
    MvPowerSeries.coeff («R» := K) e ((MvPowerSeries.C a : R) * b) = 0 := by
  have hw' : ((Finsupp.weight W e : ℕ) : ℕ∞) < (N : ℕ∞) := ENat.coe_lt_coe.mpr hw
  have hzero : MvPowerSeries.coeff («R» := K) e b = 0 :=
    MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder W (f := b) (d := e) (hw'.trans_le hb)
  exact (MvPowerSeries.coeff_C_mul e b a).trans (by rw [hzero, mul_zero])

theorem originalD5AmbientOrbitDiagonalTerm_coeff_zero (s : D5McKayUpperRing K)
    (e : Chart.Axis →₀ ℕ) (m : ℕ) (hw : Finsupp.weight W e < 4 * m) :
    MvPowerSeries.coeff («R» := K) e (originalD5AmbientOrbitDiagonalTerm K s m) = 0 :=
  originalD5AmbientOrbitScale_coeff_zero K e
    (MvPowerSeries.coeff («R» := K) (originalD5UpperEvenDiagonalExponent m) s)
    (originalD5AmbientOrbitU K ^ m) (4 * m) hw (originalD5AmbientOrbitU_pow_weight K m)

theorem originalD5AmbientOrbitPairTerm_coeff_zero (i : K) (s : D5McKayUpperRing K)
    (e : Chart.Axis →₀ ℕ) (p : ℕ × ℕ) (hw : Finsupp.weight W e < 2 * p.1 + 6 * p.2) :
    MvPowerSeries.coeff («R» := K) e (originalD5AmbientOrbitPairTerm K i s p) = 0 :=
  originalD5AmbientOrbitScale_coeff_zero K e
    (MvPowerSeries.coeff («R» := K) (originalD5UpperSixLeftExponent p.1 p.2) s)
    (originalD5AmbientOrbitPairRepresentative K i p.1 p.2) (2 * p.1 + 6 * p.2)
    hw (originalD5AmbientOrbitPairRepresentative_weight K i p.1 p.2)

#print axioms originalD5AmbientOrbitPairRepresentative_weight
#print axioms originalD5AmbientOrbitDiagonalTerm_coeff_zero
#print axioms originalD5AmbientOrbitPairTerm_coeff_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
