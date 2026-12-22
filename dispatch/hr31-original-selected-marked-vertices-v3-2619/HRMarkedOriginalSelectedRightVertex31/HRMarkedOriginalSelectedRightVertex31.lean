import HigherReconstruction.HRMarkedOriginalSelectedComparisonCore31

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
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (dr : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))

theorem originalSelectedCF_rightVertex31 (P' : Palette h E.residual)
    (L : Unary.Strict (evenWeights h D.residual) (evenWeights h E.residual)) :
    Unary.Taylor.transfer (Unary.Taylor.linear (D.ordered h).evenFrame P'.evenFrame L)
      (evenPoint P' (((Stokes.Configuration.family (μ.changeScalar scalar)).family P').actual E.h)) =
      (selectedOrderedComparison31 D μ scalar cf dr).vertex (HigherReconstruction.OddRoof.DiscChart.Weight.source (normalized L E.h)) :=
  (Cubic.selected (μ.changeScalar scalar) (fixedLabels D.residual) (D.ordered h)).direct_target
    (D.originalSelectedWidth31) (D.originalSelectedPolynomial31 μ scalar cf) dr
    P' L (hW D.residual) E.order

#print axioms originalSelectedCF_rightVertex31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
