import HigherReconstruction.HHBarCharPolyOriginalFiberInclusion31
import HigherReconstruction.HHBarCharAlgebra

/-! The existing evaluation of the original reduced unquotiented
polynomial Homs preserves the literal compositions and object units,
with the same three Bool labels and one evaluation parameter. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open Polys

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem reducedPolyFiberEval_product31 (M : Omission T b) (i j l : Bool) (a : k)
    {p q n : ℤ} (e : p + q = n) (x : (M.reducedP j l).X p)
    (y : (M.reducedP i j).X q) :
    M.reducedPolyFiberEval31 i l a n (pmul T e x y) =
      (MatrixBar.algebra M.ad).m e
        (M.reducedPolyFiberEval31 j l a p x) (M.reducedPolyFiberEval31 i j a q y) := by
  apply Subtype.ext
  change (x.val * y.val) a = x.val a * y.val a
  rfl

theorem reducedPolyFiberEval_unit31 (M : Omission T b) (i : Bool) (a : k) :
    M.reducedPolyFiberEval31 i i a 0 (punit k T) = (MatrixBar.algebra M.ad).u := by
  apply Subtype.ext
  rfl

#print axioms reducedPolyFiberEval_product31
#print axioms reducedPolyFiberEval_unit31
end HigherReconstruction.Characteristic.K.Axis.Omission
