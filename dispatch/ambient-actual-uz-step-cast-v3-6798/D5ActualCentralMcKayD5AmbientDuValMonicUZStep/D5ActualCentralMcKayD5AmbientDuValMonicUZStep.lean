import D5ActualCentralMcKayD5AmbientDuValUZFiltration

/-! The original monic feedback step strictly raises the auxiliary
u-plus-z order; its x-linear retained piece does not lower it. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open ENat
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "ordUZ" => originalD5AmbientUZOrder K
local notation "Xx" => (MvPowerSeries.X Chart.Axis.x : Chart.Ring3 K)
local notation "Xu" => (MvPowerSeries.X Chart.Axis.u : Chart.Ring3 K)
local notation "Xz" => (MvPowerSeries.X Chart.Axis.z : Chart.Ring3 K)

private theorem originalD5AmbientUZOrder_u_mul (f : P) : (1 : ℕ∞) ≤ ordUZ (Xu * f) := by
  have hu : (1 : ℕ∞) ≤ ordUZ Xu := le_of_eq (originalD5AmbientUZOrder_X K Chart.Axis.u).symm
  have ha := add_le_add hu (zero_le (ordUZ f))
  rw [add_zero] at ha
  exact ha.trans (MvPowerSeries.le_weightedOrder_mul originalD5AmbientUZWeight)

theorem originalD5AmbientDuValUZPart_order :
    (1 : ℕ∞) ≤ ordUZ (originalD5AmbientDuValUZPart K) := by
  have ha := originalD5AmbientUZOrder_u_mul K (Xz ^ 2)
  have hb : (1 : ℕ∞) ≤ ordUZ (Xu ^ 4) := by
    rw [pow_succ' Xu 3]
    exact originalD5AmbientUZOrder_u_mul K (Xu ^ 3)
  exact (le_min ha hb).trans (MvPowerSeries.min_weightedOrder_le_add originalD5AmbientUZWeight)

theorem originalD5AmbientDuValMonicStep_UZBelowZero_succ (k : ℕ) (f : P)
    (h : originalD5AmbientUZBelowZero K k f) :
    originalD5AmbientUZBelowZero K (k + 1) (originalD5AmbientDuValMonicStep K f) := by
  have ht : (k : ℕ∞) ≤ ordUZ (originalD5AmbientXShiftTwo K f) :=
    originalD5AmbientUZOrder_of_belowZero K k _
      (originalD5AmbientUZBelowZero_shiftTwo K k f h)
  apply originalD5AmbientUZBelowZero_of_order K (k + 1) _
  change ((k + 1 : ℕ) : ℕ∞) ≤ MvPowerSeries.weightedOrder originalD5AmbientUZWeight
    (-(originalD5AmbientDuValUZPart K * originalD5AmbientXShiftTwo K f))
  rw [MvPowerSeries.weightedOrder_neg, ENat.coe_add,
    add_comm (k : ℕ∞) ((1 : ℕ) : ℕ∞)]
  exact (add_le_add (originalD5AmbientDuValUZPart_order K) ht).trans
    (MvPowerSeries.le_weightedOrder_mul originalD5AmbientUZWeight)

theorem originalD5AmbientXLinearPart_UZBelowZero (k : ℕ) (f : P)
    (h : originalD5AmbientUZBelowZero K k f) :
    originalD5AmbientUZBelowZero K k (originalD5AmbientXLinearPart K f) := by
  let a := originalD5AmbientAxisZeroRead K Chart.Axis.x f
  let fs := originalD5AmbientAxisShift K Chart.Axis.x f
  let b := originalD5AmbientAxisZeroRead K Chart.Axis.x fs
  have ha : (k : ℕ∞) ≤ ordUZ a :=
    originalD5AmbientUZOrder_of_belowZero K k a
      (originalD5AmbientUZBelowZero_zeroRead_x K k f h)
  have hb : (k : ℕ∞) ≤ ordUZ b :=
    originalD5AmbientUZOrder_of_belowZero K k b
      (originalD5AmbientUZBelowZero_zeroRead_x K k fs (originalD5AmbientUZBelowZero_shift_x K k f h))
  have hc := add_le_add (zero_le (ordUZ Xx)) hb
  rw [zero_add] at hc
  have hd : (k : ℕ∞) ≤ ordUZ (Xx * b) :=
    hc.trans (MvPowerSeries.le_weightedOrder_mul originalD5AmbientUZWeight)
  exact originalD5AmbientUZBelowZero_of_order K k _
    ((le_min ha hd).trans (MvPowerSeries.min_weightedOrder_le_add originalD5AmbientUZWeight))

#print axioms originalD5AmbientDuValUZPart_order
#print axioms originalD5AmbientDuValMonicStep_UZBelowZero_succ
#print axioms originalD5AmbientXLinearPart_UZBelowZero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
