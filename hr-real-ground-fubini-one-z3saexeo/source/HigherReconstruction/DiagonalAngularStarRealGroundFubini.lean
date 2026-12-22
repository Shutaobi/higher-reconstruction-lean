import HigherReconstruction.DiagonalAngularStarRealAxis
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory

abbrev groundProduct (n : ℕ) : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => (volume : MeasureTheory.Measure ℝ))

theorem kernel_integrable (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => kernel x) (groundProduct n) := by
  change Integrable (fun x : Fin n → ℝ => ∏ i, cauchy (x i)) (groundProduct n)
  exact MeasureTheory.Integrable.fintype_prod
    (f := fun _ : Fin n => (cauchy (K := ℝ)))
    (μ := fun _ : Fin n => (volume : MeasureTheory.Measure ℝ))
    (fun _ => RealAxis.integrable_cauchy)

theorem kernel_integral (n : ℕ) :
    (∫ x : Fin n → ℝ, kernel x ∂(groundProduct n)) = (2 * Real.pi) ^ n := by
  change (∫ x : Fin n → ℝ, ∏ i, cauchy (x i) ∂(groundProduct n)) = (2 * Real.pi) ^ n
  calc
    _ = (RealAxis.axis (cauchy (K := ℝ))) ^ Fintype.card (Fin n) :=
      MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin n)
        (μ := (volume : MeasureTheory.Measure ℝ)) (cauchy (K := ℝ))
    _ = _ := by rw [RealAxis.one_axis, Fintype.card_fin]

#print axioms kernel_integrable
#print axioms kernel_integral
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end
