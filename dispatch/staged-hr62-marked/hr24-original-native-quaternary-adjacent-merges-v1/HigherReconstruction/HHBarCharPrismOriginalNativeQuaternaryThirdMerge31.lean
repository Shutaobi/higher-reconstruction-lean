import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPrefixParity31

/-! The third constant adjacent merge on the exact original native
four-letter word. It loses j but keeps, in order, the two parities
from a and c before the signed product e,h. -/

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

theorem originalPrismNativeQuaternary_thirdMerge_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let eh : (M.reduced (time i t) (time l t)).X (q₃ + q₄) :=
      originalPrismNativeSignedMiddleProduct31 M q₃ q₄ i j l t e h
    decode k T (DiagonalBar.Prism.ev (z.co r) s
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), l),
        ((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode e))
          (MatrixBar.encode h), i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + q₄) z r i l m s t a c eh).val) := by
  intro M eh
  have hEnc : MatrixBar.encode eh =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode e))
        (MatrixBar.encode h) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad q₃ q₄ i j l t e h
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) s
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
          (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), l), (MatrixBar.encode eh, i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + q₄) z r i l m s t a c eh).val) :=
    originalPrismNativeTernaryCoeff_prefixTwo_value31 M ad p q₁ q₂ (q₃ + q₄) z r i l m s t a c eh
  rw [hEnc] at hRead
  exact hRead

#print axioms originalPrismNativeQuaternary_thirdMerge_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
