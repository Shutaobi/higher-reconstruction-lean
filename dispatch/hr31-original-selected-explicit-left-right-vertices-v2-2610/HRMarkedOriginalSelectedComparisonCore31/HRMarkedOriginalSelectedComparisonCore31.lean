import HigherReconstruction.DiagonalSelectedComplexCall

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

omit [CharZero h] in
theorem originalSelectedWidth31 : 1 < width D.residual := by
  have h := hW D.residual
  omega

include cf in
theorem originalSelectedPolynomial31 :
    (Cubic.selected (μ.changeScalar scalar) (fixedLabels D.residual) (D.ordered h)).PolynomialIdentity :=
  (polynomial_iff (μ.changeScalar scalar) (fixedLabels D.residual) (D.ordered h)).mp
    (Unsuspend.Scalar.measured_A5_change (fixedLabels D.residual) scalar μ cf)

def selectedOrderedComparison31 :
    PolyComparison.Comparison (D.ordered h) (fixedLabels D.residual) (width D.residual) :=
  (Cubic.selected (μ.changeScalar scalar) (fixedLabels D.residual) (D.ordered h)).direct
    (D.originalSelectedWidth31) (D.originalSelectedPolynomial31 μ scalar cf) dr

#print axioms originalSelectedWidth31
#print axioms originalSelectedPolynomial31
#print axioms selectedOrderedComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
