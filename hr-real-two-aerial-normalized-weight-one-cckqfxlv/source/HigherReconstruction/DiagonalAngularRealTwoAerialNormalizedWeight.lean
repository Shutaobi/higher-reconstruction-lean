import HigherReconstruction.DiagonalAngularRealTwoAerialActualOpenChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open MeasureTheory

theorem two_aerial_slot_count : Fintype.card (Slot 1 0) = 2 := by
  rw [← Fintype.card_congr axes, Fintype.card_fin]

variable {k : Type} [Field k]

/-- The actual two-aerial chart, with its already defined measure and
the convention of dividing by one common angle period per chart slot. -/
def twoAerialChartMeasure (scalar : ℝ →+* k) : Angle.Measure ℝ k 1 0 where
  integrate f := (∫ q : OpenChart ℝ 1 0, f q ∂actualOpenChartVolume) /
    (2 * Real.pi) ^ Fintype.card (Slot 1 0)
  zero := by
    change (∫ _ : OpenChart ℝ 1 0, (0 : ℝ) ∂actualOpenChartVolume) /
      (2 * Real.pi) ^ Fintype.card (Slot 1 0) = 0
    rw [integral_zero, zero_div]
  scalar := scalar

/-- Before evaluation, this is the actual signed determinant integral
divided by (2π)² and then read by the specified coefficient inclusion. -/
theorem two_cycle_weight_exact_read (scalar : ℝ →+* k) :
    (twoAerialChartMeasure scalar).weight graph =
      scalar ((∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) /
        (2 * Real.pi) ^ (2 : ℕ)) := by
  change scalar ((∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) /
    (2 * Real.pi) ^ Fintype.card (Slot 1 0)) = _
  rw [two_aerial_slot_count]

theorem two_cycle_weight_zero (scalar : ℝ →+* k) :
    (twoAerialChartMeasure scalar).weight graph = 0 := by
  rw [two_cycle_weight_exact_read, actual_rows_L1_and_zero.2, zero_div, map_zero]

#print axioms two_aerial_slot_count
#print axioms two_cycle_weight_exact_read
#print axioms two_cycle_weight_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
