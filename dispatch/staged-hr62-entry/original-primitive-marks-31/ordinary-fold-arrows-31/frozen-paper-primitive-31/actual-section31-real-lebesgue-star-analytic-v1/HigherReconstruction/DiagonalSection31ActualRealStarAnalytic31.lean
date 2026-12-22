import HigherReconstruction.DiagonalAngularStarAnalytic
import HigherReconstruction.DiagonalAngularStarRealGroundChamberSum
import HigherReconstruction.DiagonalSection31ActualRealChartLebesgue31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

/-- The literal real Cattaneo–Felder chart functionals and all arbitrary
ground-arity star identities. This does not assert Equation7 for mixed graphs. -/
def actualRealAnalytic31 : Analytic ℝ ℝ where
  positive := zero_lt_one
  τ := 2 * Real.pi
  nonzero := RealAxis.tau_pos.ne'
  scalar := RingHom.id ℝ
  chart := actualRealChartIntegral31
  zero := actualRealChartIntegral_zero31
  negative := actualRealChartIntegral_neg31
  axis := RealAxis.axis
  one_axis := RealAxis.one_axis
  whole := fun n f => ∫ x : Fin n → ℝ, f x ∂(RealGround.groundProduct n)
  fubini := fun n => by
    rw [RealAxis.one_axis]
    exact RealGround.kernel_integral n
  diagonal_null := RealGround.diagonal_null
  sum_integral := RealGround.chamber_sum_integral
  symmetry := fun _ σ => RealGround.chamber_reorder_integral σ
  restriction := RealGround.ground_chart_restriction

theorem actualRealAnalytic_scalar31 :
    actualRealAnalytic31.scalar = RingHom.id ℝ := rfl

theorem actualRealAnalytic_tau31 :
    actualRealAnalytic31.τ = (2 : ℝ) * Real.pi := rfl

theorem actualRealAnalytic_chart31 (b n : ℕ) (f : OpenChart ℝ b n → ℝ) :
    actualRealAnalytic31.chart b n f =
      ∫ x : OpenChart ℝ b n, f x ∂(actualRealChartVolume31 b n) := rfl

#print axioms actualRealAnalytic31
#print axioms actualRealAnalytic_scalar31
#print axioms actualRealAnalytic_tau31
#print axioms actualRealAnalytic_chart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
