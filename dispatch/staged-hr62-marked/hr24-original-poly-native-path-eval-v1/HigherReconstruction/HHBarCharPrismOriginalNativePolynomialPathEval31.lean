import HigherReconstruction.HHBarCharPolyOriginalFiberInclusion31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31

/-! A composable homogeneous word in the original unquotiented
polynomial two-object source evaluates letter by letter to the original
native field path. Both vertices, tags and the suspended degree are
kept; the only evaluation is the proven polynomial evaluation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

/-- A word drawn from the literal `reducedP` Homs of both Bool objects.
The left index is the target, and the degree is suspended. -/
inductive OriginalPrismNativePolynomialPath31 (M : Omission T b) :
    Bool → Bool → ℤ → Type (max u v)
  | nil (i : Bool) : OriginalPrismNativePolynomialPath31 M i i 0
  | cons (i j m : Bool) (q d : ℤ) (a : (M.reducedP j m).X d)
      (w : OriginalPrismNativePolynomialPath31 M j i q) :
      OriginalPrismNativePolynomialPath31 M m i ((d - 1) + q)

def originalPrismNativePolynomialPathEval31 (M : Omission T b) (t : k)
    {m i : Bool} {q : ℤ} (w : OriginalPrismNativePolynomialPath31 M m i q) :
    DiagonalBar.Prism.Path k (Index k T) := by
  induction w with
  | nil _ => exact []
  | cons _ j m _ d a _ ih =>
    exact (MatrixBar.encode (M.reducedPolyFiberEval31 j m t d a), j) :: ih

theorem originalPrismNativePolynomialPathEval_cons31 (M : Omission T b) (t : k)
    (i j m : Bool) (q d : ℤ) (a : (M.reducedP j m).X d)
    (w : OriginalPrismNativePolynomialPath31 M j i q) :
    originalPrismNativePolynomialPathEval31 M t (.cons i j m q d a w) =
      (MatrixBar.encode (M.reducedPolyFiberEval31 j m t d a), j) ::
        originalPrismNativePolynomialPathEval31 M t w := rfl

theorem originalPrismNativePolynomialPathEval_typed31 (M : Omission T b) (t : k)
    {m i : Bool} {q : ℤ} (w : OriginalPrismNativePolynomialPath31 M m i q) :
      OriginalPrismNativeTypedPath31 M t m i q (originalPrismNativePolynomialPathEval31 M t w) := by
  induction w with
  | nil i =>
    exact OriginalPrismNativeTypedPath31.nil i
  | cons i j m q d a w ih =>
    rw [originalPrismNativePolynomialPathEval_cons31]
    exact OriginalPrismNativeTypedPath31.cons i j m q
      (originalPrismNativePolynomialPathEval31 M t w) d (M.reducedPolyFiberEval31 j m t d a) ih

#print axioms OriginalPrismNativePolynomialPath31
#print axioms originalPrismNativePolynomialPathEval31
#print axioms originalPrismNativePolynomialPathEval_cons31
#print axioms originalPrismNativePolynomialPathEval_typed31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
