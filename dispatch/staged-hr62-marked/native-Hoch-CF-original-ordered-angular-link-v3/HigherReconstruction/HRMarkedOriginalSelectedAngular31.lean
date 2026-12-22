import HigherReconstruction.HRMarkedOriginalSelectedPureA431
import HigherReconstruction.HRMarkedOriginalSelectedPrimitiveCross31

/-! The original odd upstairs route, its downstairs map, and the even
link from the very same selected program and chart coefficients. -/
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

universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data h I J) (E : Data h I' J')
  {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem selectedOrderedAngularLink31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (existsModel : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (r : D.Recovered E) :
    AngularLink ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h))
      ((Stokes.Configuration.family (μ.changeScalar scalar)).family P')
      D.o.isSome (width D.residual : ℤ) D.h E.h := by
  have p₀ := originalSelectedPureA4_left31 D μ scalar cf
  have p₁ := originalSelectedPureA4_right31 D E μ scalar P' r.1 p₀
  obtain ⟨q⟩ := originalSelectedPrimitiveCross31 D E μ scalar P' existsModel along cmp p₀ p₁ r
  exact by_bare _ _ p₀ p₁ D.order E.order cos q dr (large D.residual)

#print axioms selectedOrderedAngularLink31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
