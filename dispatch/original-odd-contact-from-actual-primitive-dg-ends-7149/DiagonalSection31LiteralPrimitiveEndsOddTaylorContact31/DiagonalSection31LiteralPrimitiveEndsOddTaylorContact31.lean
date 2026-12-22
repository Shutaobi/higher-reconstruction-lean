import HigherReconstruction.DiagonalSection31RecoveredFromLiteralPrimitive31
import HigherReconstruction.DiagonalSection31OriginalOrderedLiteralOddContact31

/-! Original-field Proposition 3.1 with the chosen primitive dg ends
as inputs. No comparison of ambient dg categories, preserving u, or
fixed Hochschild cocycle is an additional hypothesis. The separate
published comparisons on the exact selected source remain explicit. -/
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
open PointRecovery.Morita (Zigzag)
universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data h I J) (E : Data h I' J')
  {K : Type z} [Field K] [LinearOrder K]

theorem from_literal_primitive_ends_odd_taylor_contact31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (crossing : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (evenDR : D.o.isSome = false → DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (oddDR : D.o.isSome = true →
      Grid.DR22ActualOddInput31 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (sq : D.o.isSome = true → ∃ a : h, a*a = -1)
    (sq' : E.o.isSome = true → ∃ a : h, a*a = -1)
    (z : Zigzag D.literalPrimitiveDGEnd31 E.literalPrimitiveDGEnd31) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h :=
  D.from_ordered_complex_literal_odd31 E μ scalar cf (E.ordered h)
    crossing cmp cos evenDR oddDR (D.recovered_from_literal_primitive_ends31 E sq sq' z)

#print axioms from_literal_primitive_ends_odd_taylor_contact31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
