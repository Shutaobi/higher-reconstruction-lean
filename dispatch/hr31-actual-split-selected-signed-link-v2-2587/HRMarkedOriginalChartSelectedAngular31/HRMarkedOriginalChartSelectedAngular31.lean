import HigherReconstruction.HRMarkedOriginalSelectedAngular31
import HigherReconstruction.DiagonalPaintAtlas

/-! Pin the input to the original normalized two charts' actual diagrams.
The output retains the link on the charts' own residual series and
chosen CF family, with neither an arbitrary HExt zigzag nor a period mark. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data

open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open PointRecovery PointRecovery.Morita

universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data h I J) (E : Data h I' J')
  {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem originalChartRecovered31
    (H : Hoch.Uniform.{0,0} h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (p : Route D.chart.geometry E.chart.geometry) :
    D.Recovered E :=
  D.from_points E (fun t => sq (.inl t)) (fun t => sq (.inr t))
    (D.chart.proposition25_uniform E.chart D.blocks E.blocks H D.normal E.normal p)

theorem originalChartSelectedAngularLink31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (existsModel : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (H : Hoch.Uniform.{0,0} h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (p : Route D.chart.geometry E.chart.geometry) :
    AngularLink ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h))
      ((Stokes.Configuration.family (μ.changeScalar scalar)).family P')
      D.o.isSome (width D.residual : ℤ) D.h E.h :=
  D.selectedOrderedAngularLink31 E μ scalar cf P' existsModel along cmp cos dr
    (D.originalChartRecovered31 E H sq p)

#print axioms originalChartRecovered31
#print axioms originalChartSelectedAngularLink31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
