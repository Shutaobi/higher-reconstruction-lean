import HigherReconstruction.HHBarCharPrismOriginalNativePolynomialPathEval31
import HigherReconstruction.HHBarCharPolyOriginalFiberProductUnit31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31

/-! The first adjacent merge of an actual polynomial word evaluates
to the original signed native merge. Its left arrow gets the single
suspended sign. The middle vertex disappears, the true source of the
merged arrow is retained, and the very same suffix is evaluated. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

private theorem originalPrismPolyFiberEval_C_smul31 (M : Omission T b) (j m : Bool)
    (t a : k) (d : ℤ) (x : (M.reducedP j m).X d) :
    M.reducedPolyFiberEval31 j m t d ((_root_.Polynomial.C a) • x) =
      a • M.reducedPolyFiberEval31 j m t d x := by
  apply Subtype.ext
  change (((_root_.Polynomial.C a) • x.val) t) = a • x.val t
  rw [Polys.scalar, _root_.Polynomial.eval_C]

theorem originalPrismNativePolynomialSignedMiddle_eval31 (M : Omission T b) (t : k)
    (s j m : Bool) (d e : ℤ) (a : (M.reducedP j m).X d) (c : (M.reducedP s j).X e) :
    M.reducedPolyFiberEval31 s m t (d + e)
      (pmul T rfl ((_root_.Polynomial.C (koszulSign k (d - 1))) • a) c) =
      originalPrismNativeSignedMiddleProduct31 M d e s j m t
        (M.reducedPolyFiberEval31 j m t d a) (M.reducedPolyFiberEval31 s j t e c) := by
  rw [M.reducedPolyFiberEval_product31 s j m t rfl,
    originalPrismPolyFiberEval_C_smul31]
  apply Subtype.ext
  rfl

theorem originalPrismNativePolynomialPathEval_headMerge31 (M : Omission T b) (t : k)
    (i s j m : Bool) (q d e : ℤ)
    (a : (M.reducedP j m).X d) (c : (M.reducedP s j).X e)
    (w : OriginalPrismNativePolynomialPath31 M s i q) :
    originalPrismNativePolynomialPathEval31 M t
        (.cons i s m q (d + e)
          (pmul T rfl ((_root_.Polynomial.C (koszulSign k (d - 1))) • a) c) w) =
      ((source M.ad).mul
        (parityX (MatrixBar.g (k := k) (T := T))
          (MatrixBar.encode (M.reducedPolyFiberEval31 j m t d a)))
        (MatrixBar.encode (M.reducedPolyFiberEval31 s j t e c)), s) ::
          originalPrismNativePolynomialPathEval31 M t w := by
  rw [originalPrismNativePolynomialPathEval_cons31,
    originalPrismNativePolynomialSignedMiddle_eval31 M t s j m d e a c]
  exact congrArg (fun v : L k (Index k T) => (v, s) :: originalPrismNativePolynomialPathEval31 M t w)
    (originalPrismNativeSignedMiddleProduct_encode31 M M.ad d e s j m t
      (M.reducedPolyFiberEval31 j m t d a) (M.reducedPolyFiberEval31 s j t e c))

#print axioms originalPrismNativePolynomialSignedMiddle_eval31
#print axioms originalPrismNativePolynomialPathEval_headMerge31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
