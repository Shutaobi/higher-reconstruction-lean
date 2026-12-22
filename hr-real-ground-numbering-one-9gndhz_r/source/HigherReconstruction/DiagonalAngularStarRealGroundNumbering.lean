import HigherReconstruction.DiagonalAngularStarRealGroundNormalized
import HigherReconstruction.DiagonalAngularSlotOrientation

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {n : ℕ}

theorem ground_chart_integrate_neg (scalar : ℝ →+* k) (f : OpenChart ℝ 0 n → ℝ) :
    (groundChartMeasure n scalar).integrate (-f) =
      -(groundChartMeasure n scalar).integrate f := by
  change (∫ x : OpenChart ℝ 0 n, (-f) x ∂(chartVolume n)) /
      (2 * Real.pi) ^ Fintype.card (Slot 0 n) =
    -((∫ x : OpenChart ℝ 0 n, f x ∂(chartVolume n)) /
      (2 * Real.pi) ^ Fintype.card (Slot 0 n))
  rw [integral_neg', neg_div]

theorem ground_chart_permute_weight (scalar : ℝ →+* k) (G : Decorated P 0 n)
    (π : Equiv.Perm (Slot 0 n)) :
    (groundChartMeasure n scalar).weight (permute G π).toGraph =
      (Equiv.Perm.sign π : ℤ) * (groundChartMeasure n scalar).weight G.toGraph := by
  rw [Angle.Measure.weight, Angle.Measure.weight]
  simp only [permute_determinant]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with d | d
  · simp only [d, Units.val_one, Int.cast_one, one_mul]
  · simp only [d, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    change (groundChartMeasure n scalar).scalar ((groundChartMeasure n scalar).integrate
      (-(fun x => (G.rows x.val).det))) = _
    rw [ground_chart_integrate_neg, map_neg]

theorem ground_chart_permute_packet (scalar : ℝ →+* k) (G : Decorated P 0 n)
    (π : Equiv.Perm (Slot 0 n)) :
    (permute G π).packet (groundChartMeasure n scalar) =
      G.packet (groundChartMeasure n scalar) := by
  rw [Decorated.packet, Decorated.packet, permute_flags, ground_chart_permute_weight]
  have h : (fun v => (Equiv.Perm.sign π : ℤ) * (groundChartMeasure n scalar).weight G.toGraph *
      (permute G π).prefactor v) =
      fun v => (groundChartMeasure n scalar).weight G.toGraph * G.prefactor v := by
    funext v
    change _ * ((Equiv.Perm.sign π : ℤ) * G.prefactor v) = _
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with d | d <;> simp [d]
  rw [h]
  rfl

#print axioms ground_chart_integrate_neg
#print axioms ground_chart_permute_weight
#print axioms ground_chart_permute_packet
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end
