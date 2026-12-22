import HigherReconstruction.DiagonalAngularRealTwoAerialSelectedContribution

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open MeasureTheory
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem selected_two_cycle_integral_zero (P : Palette k I) (A : Star.Analytic ℝ k)
    (o : HigherReconstruction.OddRoof.DiscChart.Weight.Labels I)
    (j : Fin 2 → HigherReconstruction.OddRoof.DiscChart.Weight.Key I)
    (w : Fin 0 → HigherReconstruction.OddRoof.Taylor.Prism.E P)
    (hτ : A.τ = 2 * Real.pi)
    (hchart : A.chart 1 0 (fun q => (graph.rows q.val).det) =
      ∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) :
    Motion.Stokes.Configuration.integral P o j w (A.volumes 1 0) = 0 := by
  unfold Motion.Stokes.Configuration.integral
  apply Finset.sum_eq_zero
  intro t _
  exact selected_two_cycle_contribution_zero P A o j w t.val.1 t.val.2 hτ hchart

#print axioms selected_two_cycle_integral_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
