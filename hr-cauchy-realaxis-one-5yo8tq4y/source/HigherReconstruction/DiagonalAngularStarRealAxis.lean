import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import HigherReconstruction.DiagonalAngularStarChamber

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealAxis
open MeasureTheory

/-- Ordinary (unnormalized) Lebesgue integral in the positive real coordinate. -/
def axis (f : ℝ → ℝ) : ℝ := ∫ t : ℝ, f t

private theorem cauchy_real (t : ℝ) :
    cauchy t = 2 * (1 + t ^ 2)⁻¹ := by
  rw [cauchy, div_eq_mul_inv, add_comm (t ^ 2) (1 : ℝ)]

theorem integrable_cauchy : Integrable (cauchy (K := ℝ)) := by
  change Integrable (fun t : ℝ => cauchy t)
  simp_rw [cauchy_real]
  exact integrable_inv_one_add_sq.const_mul (2 : ℝ)

/-- The `one_axis` field at the actual Lebesgue axis and τ = 2π. -/
theorem one_axis : axis (cauchy (K := ℝ)) = 2 * Real.pi := by
  unfold axis
  simp_rw [cauchy_real]
  rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]

theorem tau_pos : 0 < (2 : ℝ) * Real.pi := mul_pos (by norm_num) Real.pi_pos

#print axioms integrable_cauchy
#print axioms one_axis
#print axioms tau_pos
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealAxis
end
