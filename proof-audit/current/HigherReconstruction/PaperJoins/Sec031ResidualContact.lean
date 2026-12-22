import HigherReconstruction.DiagonalSelectedComplexCall
import HigherReconstruction.DiagonalSection31RecoveredFromLiteralPrimitive31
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
theorem audit31_literal_join (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (exists_model : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (sqD : D.o.isSome = true → ∃ a : h, a*a = -1)
    (sqE : E.o.isSome = true → ∃ a : h, a*a = -1)
    (zPrim : HigherReconstruction.PointRecovery.Morita.Zigzag
      D.literalPrimitiveDGEnd31 E.literalPrimitiveDGEnd31) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  have r : D.Recovered E := D.recovered_from_literal_primitive_ends31 E sqD sqE zPrim
  exact ⟨r.1, r.2.1, D.from_ordered_complex E μ scalar cf P'
    exists_model along cmp cos dr dr' r⟩
#check audit31_literal_join
#print axioms audit31_literal_join
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
