import HigherReconstruction.DiagonalAngularStarRealGroundChart
import HigherReconstruction.DiagonalAngularStarRealGroundChamberSum

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap

theorem ground_chart_factorial_integral (n : ℕ) :
    (n.factorial : ℝ) *
      (∫ x : OpenChart ℝ 0 n, kernel ((orderedEquiv (K := ℝ) zero_lt_one n x).val)
        ∂(chartVolume n)) = (2 * Real.pi) ^ n := by
  rw [← ground_chart_restriction n]
  exact chamber_factorial_integral n

theorem ground_chart_scaled_factorial (n : ℕ) :
    (n.factorial : ℝ) *
      ((∫ x : OpenChart ℝ 0 n, kernel ((orderedEquiv (K := ℝ) zero_lt_one n x).val)
          ∂(chartVolume n)) / (2 * Real.pi) ^ Fintype.card (Slot 0 n)) = 1 := by
  rw [← mul_div_assoc, ground_chart_factorial_integral, Fintype.card_congr (down n),
    Fintype.card_fin, div_self (pow_ne_zero n RealAxis.tau_pos.ne')]

variable {k : Type} [Field k]

/-- One aerial vertex only: ordinary chart Lebesgue integral divided once,
by the angle convention raised to the actual number of chart coordinates. -/
def groundChartMeasure (n : ℕ) (scalar : ℝ →+* k) : Angle.Measure ℝ k 0 n where
  integrate f := (∫ x : OpenChart ℝ 0 n, f x ∂(chartVolume n)) /
    (2 * Real.pi) ^ Fintype.card (Slot 0 n)
  zero := by
    change (∫ _ : OpenChart ℝ 0 n, (0 : ℝ) ∂(chartVolume n)) /
      (2 * Real.pi) ^ Fintype.card (Slot 0 n) = 0
    rw [integral_zero, zero_div]
  scalar := scalar

theorem ground_chart_normalized (n : ℕ) (scalar : ℝ →+* k) :
    Normalized (groundChartMeasure n scalar) := by
  have h := congrArg scalar (ground_chart_scaled_factorial n)
  rw [map_mul, map_natCast, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem ground_chart_graph_weight (n : ℕ) (scalar : ℝ →+* k) :
    (groundChartMeasure n scalar).weight (graph n) = (n.factorial : k)⁻¹ :=
  (weight _).trans (ground_chart_normalized n scalar)

variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]
  {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

theorem ground_chart_first_read (scalar : ℝ →+* k) (js : Fin 1 → Weight.Key I)
    (w : Fin n → E B) :
    B.basic.repr (mixed o js w (groundChartMeasure n scalar) (rows B o js n)) =
      Cut.singleton B o (js 0) (List.ofFn w) :=
  first_read B o js w _ (ground_chart_normalized n scalar)

theorem ground_chart_actual_first (scalar : ℝ →+* k) (js : Fin 1 → Weight.Key I)
    (w : Fin n → E B) (W : ℕ) (hj : 1 ≤ Weight.wt W (js 0)) :
    B.basic.repr (mixed o js w (groundChartMeasure n scalar) (rows B o js n)) =
      Cut.actualFirst B o W (Weight.deg (js 0).s (js 0).r)
        (Cut.keyAtom (js 0) 1) (List.ofFn w) :=
  actual_first B o js w _ (ground_chart_normalized n scalar) W hj

#print axioms ground_chart_factorial_integral
#print axioms ground_chart_scaled_factorial
#print axioms ground_chart_normalized
#print axioms ground_chart_graph_weight
#print axioms ground_chart_first_read
#print axioms ground_chart_actual_first
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end
