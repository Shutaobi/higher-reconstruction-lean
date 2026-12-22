import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPrefixParity31

/-! The first two constant adjacent merges on the exact original
native four-letter word. The first loses m and has no surviving prefix;
the second loses l and retains only the parity of a. -/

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

theorem originalPrismNativeQuaternary_firstMerge_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let ac : (M.reduced (time l t) (time s t)).X (q₁ + q₂) :=
      originalPrismNativeSignedMiddleProduct31 M q₁ q₂ l m s t a c
    decode k T (DiagonalBar.Prism.ev (z.co r) s
      [((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c), l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]) =
      (originalPrismNativeTernaryCoeff31 M ad p (q₁ + q₂) q₃ q₄ z r i j l s t ac e h).val := by
  intro M ac
  have hEnc : MatrixBar.encode ac =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad q₁ q₂ l m s t a c
  have hRead :
      (originalPrismNativeTernaryCoeff31 M ad p (q₁ + q₂) q₃ q₄ z r i j l s t ac e h).val =
        decode k T (DiagonalBar.Prism.ev (z.co r) s
          [(MatrixBar.encode ac, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]) :=
    originalPrismNativeTernaryCoeff_value31 M ad p (q₁ + q₂) q₃ q₄ z r i j l s t ac e h
  rw [hEnc] at hRead
  exact hRead.symm

theorem originalPrismNativeQuaternary_secondMerge_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let ce : (M.reduced (time j t) (time m t)).X (q₂ + q₃) :=
      originalPrismNativeSignedMiddleProduct31 M q₂ q₃ j l m t c e
    decode k T (DiagonalBar.Prism.ev (z.co r) s
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
        ((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c))
          (MatrixBar.encode e), j), (MatrixBar.encode h, i)]) =
      koszulSign k (q₁ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + q₃) q₄ z r i j m s t a ce h).val := by
  intro M ce
  have hEnc : MatrixBar.encode ce =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c))
        (MatrixBar.encode e) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad q₂ q₃ j l m t c e
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) s
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m), (MatrixBar.encode ce, j), (MatrixBar.encode h, i)]) =
      koszulSign k (q₁ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + q₃) q₄ z r i j m s t a ce h).val :=
    originalPrismNativeTernaryCoeff_prefixOne_value31 M ad p q₁ (q₂ + q₃) q₄ z r i j m s t a ce h
  rw [hEnc] at hRead
  exact hRead

#print axioms originalPrismNativeQuaternary_firstMerge_value31
#print axioms originalPrismNativeQuaternary_secondMerge_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
