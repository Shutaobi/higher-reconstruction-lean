import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryPrefixThree31
import HigherReconstruction.HHBarCharPrismOriginalNativeFibreShear31

/-! The fourth exact negative replacement with all three surviving
prefix signs. Distinguish the original pure shear from the native
fibre differential in the fourth slot. -/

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

theorem originalPrismNativeQuaternaryI1_fourth_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let sh : (M.reduced (time i t) (time j t)).X (q₄ + 1) :=
      originalPrismNativeFibreShear31 ad hx hw q₄ i j t h
    decode k T (-DiagonalBar.Prism.ev (z.co r) s
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), l),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode e), j), (W.shear j i (MatrixBar.encode h), i)]) =
      -(koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (koszulSign k (q₃ - 1) •
        (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e sh).val))) := by
  intro M W sh
  have hEnc : MatrixBar.encode sh = W.shear j i (MatrixBar.encode h) :=
    originalPrismNativeFibreShear_encode31 ad hx hw q₄ i j t h
  have hRead : decode k T (DiagonalBar.Prism.ev (z.co r) s
        [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
          (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), l),
          (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode e), j), (MatrixBar.encode sh, i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (koszulSign k (q₃ - 1) •
        (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e sh).val)) :=
    originalPrismNativeQuaternaryCoeff_prefixThree_value31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e sh
  rw [hEnc] at hRead
  rw [map_neg, hRead]

theorem originalPrismNativeQuaternaryFourthDifferential_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let dh := (M.reduced (time i t) (time j t)).d q₄ h
    decode k T (-DiagonalBar.Prism.ev (z.co r) s
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), l),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode e), j), (MatrixBar.encode dh, i)]) =
      -(koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (koszulSign k (q₃ - 1) •
        (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e dh).val))) := by
  intro M dh
  rw [map_neg]
  exact congrArg (fun y : ordinary k I => -y)
    (originalPrismNativeQuaternaryCoeff_prefixThree_value31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e dh)

#print axioms originalPrismNativeQuaternaryI1_fourth_value31
#print axioms originalPrismNativeQuaternaryFourthDifferential_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
