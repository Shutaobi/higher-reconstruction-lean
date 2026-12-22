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

theorem originalSelectedCF_leftVertex31 :
    (selectedOrderedComparison31 D μ scalar cf dr).vertex (HigherReconstruction.OddRoof.DiscChart.Weight.source D.h) =
      evenPoint (D.ordered h)
        (((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).actual D.h) :=
  by
    let V := μ.changeScalar scalar
    let P := D.ordered h
    let o := fixedLabels D.residual
    let C := Cubic.selected V o P
    let f := HigherReconstruction.OddRoof.DiscChart.Weight.source D.h
    have hv : (C.direct D.originalSelectedWidth31 (D.originalSelectedPolynomial31 μ scalar cf) dr).vertex f =
        evenPoint P ((C.geometry.family P).actual D.h) :=
      C.direct_origin D.originalSelectedWidth31 (D.originalSelectedPolynomial31 μ scalar cf) dr
        (hW D.residual) D.order
    have hg : C.geometry = Stokes.Configuration.family V := Stokes.Configuration.same V o P
    have he : evenPoint P ((C.geometry.family P).actual D.h) =
        evenPoint P (((Stokes.Configuration.family V).family P).actual D.h) :=
      congrArg (fun G : LaurentRoof.Edge.Geometry K h => evenPoint P ((G.family P).actual D.h)) hg
    exact hv.trans he

#print axioms originalSelectedCF_leftVertex31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
