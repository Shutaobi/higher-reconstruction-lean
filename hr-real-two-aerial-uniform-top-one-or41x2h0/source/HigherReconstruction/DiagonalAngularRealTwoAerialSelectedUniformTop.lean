import HigherReconstruction.DiagonalAngularRealTwoAerialSelectedSum
import HigherReconstruction.HHAngularCFUniform

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open MeasureTheory
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem selected_uniform_top_two_cycle_zero (P : Palette k I) (A : Star.Analytic ℝ k)
    (o : HigherReconstruction.OddRoof.DiscChart.Weight.Labels I)
    (j₀ j₁ : HigherReconstruction.OddRoof.DiscChart.Weight.Key I)
    (hτ : A.τ = 2 * Real.pi)
    (hchart : A.chart 1 0 (fun q => (graph.rows q.val).det) =
      ∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) :
    Motion.Stokes.Configuration.top o P A.volumes [j₀, j₁] [] = 0 := by
  change P.basic.repr
    (Motion.Stokes.Configuration.integral P o ([j₀, j₁].get)
      (([] : List (HigherReconstruction.OddRoof.Taylor.Prism.E P)).get)
      (A.volumes 1 0)) = 0
  rw [selected_two_cycle_integral_zero P A o _ _ hτ hchart, map_zero]

#print axioms selected_uniform_top_two_cycle_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
