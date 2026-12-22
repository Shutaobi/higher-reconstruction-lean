import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryPrefixParity31

/-! The two positive adjacent compositions in the constant inner face
of the original target-first triple [(a,l),(c,j),(e,i)]. The first loses
l with no surviving prefix; the second loses j and keeps parityX on
the original first letter. Each composition is read in its own
original native Hom. This is not the complete ternary differential. -/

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

theorem originalPrismNativeTernary_firstMerge_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let ac : (M.reduced (time j t) (time m t)).X (q₁ + q₂) :=
      originalPrismNativeSignedMiddleProduct31 M q₁ q₂ j l m t a c
    decode k T (DiagonalBar.Prism.ev (z.co r) m
      [((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c), j), (MatrixBar.encode e, i)]) =
      (originalPrismNativeBinaryCoeff31 M ad p (q₁ + q₂) q₃ z r i j m t ac e).val := by
  intro M ac
  have hEnc : MatrixBar.encode ac =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad q₁ q₂ j l m t a c
  have hRead : (originalPrismNativeBinaryCoeff31 M ad p (q₁ + q₂) q₃ z r i j m t ac e).val =
      decode k T (DiagonalBar.Prism.ev (z.co r) m [(MatrixBar.encode ac, j), (MatrixBar.encode e, i)]) :=
    originalPrismNativeBinaryCoeff_value31 M ad p (q₁ + q₂) q₃ z r i j m t ac e
  rw [hEnc] at hRead
  exact hRead.symm

theorem originalPrismNativeTernary_secondMerge_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let ce : (M.reduced (time i t) (time l t)).X (q₂ + q₃) :=
      originalPrismNativeSignedMiddleProduct31 M q₂ q₃ i j l t c e
    decode k T (DiagonalBar.Prism.ev (z.co r) m
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
        ((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c))
          (MatrixBar.encode e), i)]) =
      koszulSign k (q₁ - 1) •
        (originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + q₃) z r i l m t a ce).val := by
  intro M ce
  have hEnc : MatrixBar.encode ce =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c))
        (MatrixBar.encode e) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad q₂ q₃ i j l t c e
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) m
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l), (MatrixBar.encode ce, i)]) =
      koszulSign k (q₁ - 1) •
        (originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + q₃) z r i l m t a ce).val :=
    originalPrismNativeBinaryCoeff_prefixParity_value31 M ad p q₁ (q₂ + q₃) z r i l m t a ce
  rw [hEnc] at hRead
  exact hRead

#print axioms originalPrismNativeTernary_firstMerge_value31
#print axioms originalPrismNativeTernary_secondMerge_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
