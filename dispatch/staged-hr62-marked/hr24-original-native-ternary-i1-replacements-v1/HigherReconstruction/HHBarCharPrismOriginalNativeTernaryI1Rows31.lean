import HigherReconstruction.HHBarCharPrismOriginalNativeFibreShear31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPrefixParity31

/-! Exactly the three negative input replacements of the original
ternary I1 face. Each replaced arrow is the actual pure homogeneous
shear in its own native Hom, with no additional merge or lag term. -/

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

theorem originalPrismNativeTernaryI1_first_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let sa : (M.reduced (time l t) (time m t)).X (q₁ + 1) :=
      originalPrismNativeFibreShear31 ad hx hw q₁ l m t a
    decode k T (-DiagonalBar.Prism.ev (z.co r) m
        [(W.shear m l (MatrixBar.encode a), l),
          (MatrixBar.encode c, j),
          (MatrixBar.encode e, i)]) =
      -((originalPrismNativeTernaryCoeff31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t sa c e).val) := by
  intro M W sa
  have hEnc : MatrixBar.encode sa = W.shear m l (MatrixBar.encode a) :=
    originalPrismNativeFibreShear_encode31 ad hx hw q₁ l m t a
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) m
        [(MatrixBar.encode sa, l),
          (MatrixBar.encode c, j),
          (MatrixBar.encode e, i)]) =
      (originalPrismNativeTernaryCoeff31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t sa c e).val :=
    (originalPrismNativeTernaryCoeff_value31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t sa c e).symm
  rw [hEnc] at hRead
  rw [map_neg, hRead]

theorem originalPrismNativeTernaryI1_second_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let sc : (M.reduced (time j t) (time l t)).X (q₂ + 1) :=
      originalPrismNativeFibreShear31 ad hx hw q₂ j l t c
    decode k T (-DiagonalBar.Prism.ev (z.co r) m
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
          (W.shear l j (MatrixBar.encode c), j),
          (MatrixBar.encode e, i)]) =
      -(koszulSign k (q₁ - 1) • (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a sc e).val) := by
  intro M W sc
  have hEnc : MatrixBar.encode sc = W.shear l j (MatrixBar.encode c) :=
    originalPrismNativeFibreShear_encode31 ad hx hw q₂ j l t c
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) m
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
          (MatrixBar.encode sc, j),
          (MatrixBar.encode e, i)]) =
      koszulSign k (q₁ - 1) • (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a sc e).val :=
    originalPrismNativeTernaryCoeff_prefixOne_value31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a sc e
  rw [hEnc] at hRead
  rw [map_neg, hRead]

theorem originalPrismNativeTernaryI1_third_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let se : (M.reduced (time i t) (time j t)).X (q₃ + 1) :=
      originalPrismNativeFibreShear31 ad hx hw q₃ i j t e
    decode k T (-DiagonalBar.Prism.ev (z.co r) m
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
          (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), j),
          (W.shear j i (MatrixBar.encode e), i)]) =
      -(koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c se).val)) := by
  intro M W se
  have hEnc : MatrixBar.encode se = W.shear j i (MatrixBar.encode e) :=
    originalPrismNativeFibreShear_encode31 ad hx hw q₃ i j t e
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) m
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
          (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), j),
          (MatrixBar.encode se, i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c se).val) :=
    originalPrismNativeTernaryCoeff_prefixTwo_value31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c se
  rw [hEnc] at hRead
  rw [map_neg, hRead]

#print axioms originalPrismNativeTernaryI1_first_value31
#print axioms originalPrismNativeTernaryI1_second_value31
#print axioms originalPrismNativeTernaryI1_third_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
