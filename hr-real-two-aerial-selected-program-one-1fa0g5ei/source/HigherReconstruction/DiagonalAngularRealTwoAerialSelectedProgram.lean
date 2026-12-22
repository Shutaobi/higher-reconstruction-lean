import HigherReconstruction.DiagonalAngularRealTwoAerialSelectedUniformTop
import HigherReconstruction.HHAngularCFTop

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open MeasureTheory
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem selected_program_two_cycle_zero (P : Palette k I) (A : Star.Analytic ℝ k)
    (o : HigherReconstruction.OddRoof.DiscChart.Weight.Labels I)
    (j₀ j₁ : HigherReconstruction.OddRoof.DiscChart.Weight.Key I)
    (hτ : A.τ = 2 * Real.pi)
    (hchart : A.chart 1 0 (fun q => (graph.rows q.val).det) =
      ∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) :
    (Cubic.selected A o P).program.table o [j₀, j₁] [] = 0 := by
  rw [Motion.Stokes.Configuration.selected_eq, Motion.Stokes.Configuration.all_slots]
  exact selected_uniform_top_two_cycle_zero P A o j₀ j₁ hτ hchart

#print axioms selected_program_two_cycle_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
