import HigherReconstruction.DiagonalSection31AllPrimitiveImageEnd31
import HigherReconstruction.DiagonalSection31LiteralPrimitiveEndsOddTaylorContact31
import HigherReconstruction.DiagonalBRTVPublishedSameArrowCrossing31

/-! Frozen Proposition 3.1 for two actual primitive-idempotent images.
The two internally proved primitive-end comparisons connect the given
dg zigzag to the same-field selected literal odd contact argument. No
locality, preservation of u, or marked Hochschild class is added. -/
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
open DiagonalPowerBoxes
universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data h I J) (E : Data h I' J')
  {K : Type z} [Field K] [LinearOrder K]

theorem from_arbitrary_primitive_ends_odd_taylor_contact31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (inverse : PublishedSingleArrowHomotopyInverse31.{0,0} h) (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (evenDR : D.o.isSome = false → DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (oddDR : D.o.isSome = true →
      Grid.DR22ActualOddInput31 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (sq : D.o.isSome = true → ∃ a : h, a*a = -1)
    (sq' : E.o.isSome = true → ∃ a : h, a*a = -1)
    {U : DiagonalRight.Probe (R h I) (PointRecovery.curvature D.potential)}
    {V : DiagonalRight.Probe (R h I') (PointRecovery.curvature E.potential)}
    (iD : (D.pointImagePair31 U).Hom false true 0) (pD : (D.pointImagePair31 U).Hom true false 0)
    (sD : (D.pointImagePair31 U).comp (zero_add 0) pD iD = (D.pointImagePair31 U).ident false)
    (hD : PointRecovery.Morita.Table.Karoubi.PrimitiveHZeroIdempotent31
      ((D.pointImagePair31 U).comp (zero_add 0) iD pD))
    (iE : (E.pointImagePair31 V).Hom false true 0) (pE : (E.pointImagePair31 V).Hom true false 0)
    (sE : (E.pointImagePair31 V).comp (zero_add 0) pE iE = (E.pointImagePair31 V).ident false)
    (hE : PointRecovery.Morita.Table.Karoubi.PrimitiveHZeroIdempotent31
      ((E.pointImagePair31 V).comp (zero_add 0) iE pE))
    (p : Zigzag (Characteristic.Upper.Endk (algebraMap h (R h I)) U)
      (Characteristic.Upper.Endk (algebraMap h (R h I')) V)) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  have left := D.arbitrary_primitive_image_end31 iD pD sD hD sq
  have right := E.arbitrary_primitive_image_end31 iE pE sE hE sq'
  have z' : Zigzag D.literalPrimitiveDGEnd31 E.literalPrimitiveDGEnd31 :=
    left.symm.trans (p.trans right)
  exact D.from_literal_primitive_ends_odd_taylor_contact31 E μ scalar cf
    (crossing_from_published_same_arrow_inverse31 inverse) cmp cos evenDR oddDR sq sq' z'

#print axioms from_arbitrary_primitive_ends_odd_taylor_contact31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
