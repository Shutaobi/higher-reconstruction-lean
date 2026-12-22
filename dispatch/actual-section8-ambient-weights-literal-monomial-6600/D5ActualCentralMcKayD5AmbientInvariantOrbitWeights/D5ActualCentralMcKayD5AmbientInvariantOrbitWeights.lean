import D5ActualCentralMcKayD5AmbientInvariantOrbitRecur
import Mathlib.RingTheory.MvPowerSeries.Order

/-! The native variable weights match the upper total degrees.
Only bounds for the actual ambient seeds and the powers of u
are established here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open ENat
universe u
variable (K : Type u) [Field K]

def originalD5AmbientOrbitWeight : Chart.Axis → ℕ
  | .x => 8
  | .u => 4
  | .z => 6

abbrev originalD5AmbientOrbitOrder (f : Chart.Ring3 K) : ℕ∞ :=
  MvPowerSeries.weightedOrder originalD5AmbientOrbitWeight f

theorem originalD5AmbientOrbitOrder_X (j : Chart.Axis) :
    originalD5AmbientOrbitOrder K (X j) = ((originalD5AmbientOrbitWeight j : ℕ) : ℕ∞) := by
  change MvPowerSeries.weightedOrder originalD5AmbientOrbitWeight
    (MvPowerSeries.monomial (Finsupp.single j 1) (1 : K)) = _
  rw [MvPowerSeries.weightedOrder_monomial_of_ne_zero originalD5AmbientOrbitWeight
      (d := Finsupp.single j 1) (one_ne_zero : (1 : K) ≠ 0),
    Finsupp.weight_single, one_smul]

private theorem originalD5AmbientOrbitOrder_scalar_X (a : K) (j : Chart.Axis) :
    ((originalD5AmbientOrbitWeight j : ℕ) : ℕ∞) ≤ originalD5AmbientOrbitOrder K (C a * X j) := by
  classical
  change _ ≤ MvPowerSeries.weightedOrder originalD5AmbientOrbitWeight
    (MvPowerSeries.monomial (0 : Chart.Axis →₀ ℕ) a *
      MvPowerSeries.monomial (Finsupp.single j 1) (1 : K))
  rw [MvPowerSeries.monomial_mul_monomial (0 : Chart.Axis →₀ ℕ)
      (Finsupp.single j 1) a (1 : K), zero_add, mul_one,
    MvPowerSeries.weightedOrder_monomial originalD5AmbientOrbitWeight
      (d := Finsupp.single j 1) (a := a), Finsupp.weight_single, one_smul]
  split_ifs
  · exact le_top
  · exact le_rfl

theorem originalD5AmbientOrbitU_weight :
    (4 : ℕ∞) ≤ originalD5AmbientOrbitOrder K (originalD5AmbientOrbitU K) :=
  le_of_eq (originalD5AmbientOrbitOrder_X K Chart.Axis.u).symm

theorem originalD5AmbientOrbitSum_weight (i : K) :
    (6 : ℕ∞) ≤ originalD5AmbientOrbitOrder K (originalD5AmbientOrbitSum K i) :=
  originalD5AmbientOrbitOrder_scalar_X K (-2 * i) Chart.Axis.z

theorem originalD5AmbientOrbitDiff_weight :
    (8 : ℕ∞) ≤ originalD5AmbientOrbitOrder K (originalD5AmbientOrbitDiff K) :=
  originalD5AmbientOrbitOrder_scalar_X K 2 Chart.Axis.x

theorem originalD5AmbientOrbitU_pow_weight (m : ℕ) :
    ((4 * m : ℕ) : ℕ∞) ≤ originalD5AmbientOrbitOrder K (originalD5AmbientOrbitU K ^ m) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, ENat.coe_zero]
    exact zero_le _
  | succ m hm =>
    rw [Nat.mul_succ, ENat.coe_add, pow_succ]
    exact (add_le_add hm (originalD5AmbientOrbitU_weight K)).trans
      (MvPowerSeries.le_weightedOrder_mul originalD5AmbientOrbitWeight)

#print axioms originalD5AmbientOrbitOrder_X
#print axioms originalD5AmbientOrbitU_weight
#print axioms originalD5AmbientOrbitSum_weight
#print axioms originalD5AmbientOrbitDiff_weight
#print axioms originalD5AmbientOrbitU_pow_weight
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
