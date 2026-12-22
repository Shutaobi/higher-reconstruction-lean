import HigherReconstruction.HHBarCharPrismPrincipalJetTerms31
import HigherReconstruction.HHBarCharPolyProduct

/-! Apply literal principal reduction to the same original polynomial
inclusion equations; actual original i→j→l and both same-color units. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem literalPolyJetIncluded_product_rep31 (M : Omission T b) (i j l : Bool) (N : ℕ)
    {p q n : ℤ} (e : p + q = n) (x : (M.reducedP j l).X p) (y : (M.reducedP i j).X q) :
    principalScalarReduction31 (M.fullP i l) (_root_.Polynomial.X ^ N) n
        ((M.includeP i l).app n (pmul T e x y)) =
      principalScalarReduction31 (M.fullP i l) (_root_.Polynomial.X ^ N) n
        (pmul ∅ e ((M.includeP j l).app p x) ((M.includeP i j).app q y)) :=
  congrArg (principalScalarReduction31 (M.fullP i l) (_root_.Polynomial.X ^ N) n)
    (M.included_product i j l e x y)

theorem literalPolyJetIncluded_unit_rep31 (M : Omission T b) (i : Bool) (N : ℕ) :
    principalScalarReduction31 (M.fullP i i) (_root_.Polynomial.X ^ N) 0
        ((M.includeP i i).app 0 (punit k T)) =
      principalScalarReduction31 (M.fullP i i) (_root_.Polynomial.X ^ N) 0 (punit k ∅) :=
  congrArg (principalScalarReduction31 (M.fullP i i) (_root_.Polynomial.X ^ N) 0)
    (M.included_unit i)

#print axioms literalPolyJetIncluded_product_rep31
#print axioms literalPolyJetIncluded_unit_rep31
end HigherReconstruction.Characteristic.K.Axis.Omission
