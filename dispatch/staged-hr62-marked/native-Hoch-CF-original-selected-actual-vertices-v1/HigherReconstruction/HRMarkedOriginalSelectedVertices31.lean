import HigherReconstruction.DiagonalSelectedComplexCall

/-! Recover the actual vertices of the one selected direct comparison.
The right vertex uses the original unary downstairs map, not a new
CF quasi-isomorphism or replacement choice of the right representative. -/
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
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (dr : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))

def selectedOrderedComparison31 :
    PolyComparison.Comparison (D.ordered h) (fixedLabels D.residual) (width D.residual) :=
  let V := μ.changeScalar scalar
  let P := D.ordered h
  let o := fixedLabels D.residual
  let C := Cubic.selected V o P
  have law : A5 V o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  have hw : 1 < width D.residual := by
    have hb := hW D.residual
    omega
  C.direct hw ((polynomial_iff V o P).mp law) dr

theorem originalSelectedCF_leftVertex31 :
    (selectedOrderedComparison31 D μ scalar cf dr).vertex (Weight.source D.h) =
      evenPoint (D.ordered h)
        (((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).actual D.h) := by
  unfold selectedOrderedComparison31
  exact (Cubic.selected _ _ _).direct_origin _ _ _ (hW D.residual) D.order

theorem originalSelectedCF_rightVertex31 (P' : Palette h E.residual)
    (L : Unary.Strict (evenWeights h D.residual) (evenWeights h E.residual)) :
    Unary.Taylor.transfer (Unary.Taylor.linear (D.ordered h).evenFrame P'.evenFrame L)
      (evenPoint P' (((Stokes.Configuration.family (μ.changeScalar scalar)).family P').actual E.h)) =
      (selectedOrderedComparison31 D μ scalar cf dr).vertex (Weight.source (normalized L E.h)) := by
  unfold selectedOrderedComparison31
  exact (Cubic.selected _ _ _).direct_target _ _ _ P' L (hW D.residual) E.order

#print axioms selectedOrderedComparison31
#print axioms originalSelectedCF_leftVertex31
#print axioms originalSelectedCF_rightVertex31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
