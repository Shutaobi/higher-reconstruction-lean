import HigherReconstruction.DiagonalSection31ArbitraryPrimitiveEndsContactViaSingleDR31
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731
import HigherReconstruction.DiagonalSection31RealNormalizedA5Application31
import HigherReconstruction.DiagonalSection31ActualComplexOddRoot31

/-! The frozen complex proposition on the actual primitive dg ends.
The graph coefficients are actual normalized real Lebesgue integrals;
the only CF parameter is the cited real polynomial identity for that
fixed table, not a selected graph measure or Taylor family. -/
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

universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data ℂ I J) (E : Data ℂ I' J')

theorem from_arbitrary_complex_primitive_ends_with_published_inputs31
    (cf : Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels D.residual))
    (inverse : PublishedSingleArrowHomotopyInverse31.{0,0} ℂ) (cmp : Uniqueness.{0,0} ℂ)
    (cos : Graph.COS41.{0,0} ℂ)
    (dr : Stage.Shift.DR.Simplicial.Equivalences ℂ D.residual)
    {U : DiagonalRight.Probe (R ℂ I) (PointRecovery.curvature D.potential)}
    {V : DiagonalRight.Probe (R ℂ I') (PointRecovery.curvature E.potential)}
    (iD : (D.pointImagePair31 U).Hom false true 0) (pD : (D.pointImagePair31 U).Hom true false 0)
    (sD : (D.pointImagePair31 U).comp (zero_add 0) pD iD = (D.pointImagePair31 U).ident false)
    (hD : PointRecovery.Morita.Table.Karoubi.PrimitiveHZeroIdempotent31
      ((D.pointImagePair31 U).comp (zero_add 0) iD pD))
    (iE : (E.pointImagePair31 V).Hom false true 0) (pE : (E.pointImagePair31 V).Hom true false 0)
    (sE : (E.pointImagePair31 V).comp (zero_add 0) pE iE = (E.pointImagePair31 V).ident false)
    (hE : PointRecovery.Morita.Table.Karoubi.PrimitiveHZeroIdempotent31
      ((E.pointImagePair31 V).comp (zero_add 0) iE pE))
    (p : Zigzag (Characteristic.Upper.Endk (algebraMap ℂ (R ℂ I)) U)
      (Characteristic.Upper.Endk (algebraMap ℂ (R ℂ I')) V)) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  let A := Star.actualRealAnalytic31
  have hA : Cross.Matrix.Intrinsic.NormalizedInput A (fixedLabels D.residual) :=
    Cross.Matrix.Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 _ cf
  have law : Unsuspend.PropositionA5 A (fixedLabels D.residual) (D.ordered ℝ) :=
    D.originalSection31A5OfRealNormalizedInput31 A hA
  have sqD : D.o.isSome = true → ∃ a : ℂ, a*a = -1 :=
    section31ComplexOddRoot31 D.o.isSome
  have sqE : E.o.isSome = true → ∃ a : ℂ, a*a = -1 :=
    section31ComplexOddRoot31 E.o.isSome
  exact D.from_arbitrary_primitive_ends_via_single_dr31 E A Complex.ofRealHom law
    inverse cmp cos dr sqD sqE iD pD sD hD iE pE sE hE p

#print axioms from_arbitrary_complex_primitive_ends_with_published_inputs31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
