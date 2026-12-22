import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryInnerRow31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryFirstMerges31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryThirdMerge31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryFourthReplacement31

/-! Decode the original seven-term inner row for one fixed quadruple.
Use the three already checked native ternary merges and the exact
fourth nested prefix. The middle derivative slots are read by their
same native encodings, never evaluated at a different t. -/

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

def originalPrismNativeQuaternaryInputRowValue31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) : ordinary k I :=
  let M := deform ad hx hw
  let F := z.co r
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let h₀ := MatrixBar.encode h
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let da := (M.reduced (time m t) (time s t)).d q₁ a
  let dc := (M.reduced (time l t) (time m t)).d q₂ c
  let de := (M.reduced (time j t) (time l t)).d q₃ e
  let dh := (M.reduced (time i t) (time j t)).d q₄ h
  let B₁ := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ l m s t a c
  let B₂ := originalPrismNativeSignedMiddleProduct31 M q₂ q₃ j l m t c e
  let B₃ := originalPrismNativeSignedMiddleProduct31 M q₃ q₄ i j l t e h
  let V₁ := (originalPrismNativeQuaternaryCoeff31 M ad p (q₁ + 1) q₂ q₃ q₄ z r i j l m s t da c e h).val
  let V₂ := decode k T (DiagonalBar.Prism.ev F s [(Pa, m), (MatrixBar.encode dc, l), (e₀, j), (h₀, i)])
  let V₃ := decode k T (DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (MatrixBar.encode de, j), (h₀, i)])
  let V₄ := koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (koszulSign k (q₃ - 1) •
    (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e dh).val))
  let T₁ := (originalPrismNativeTernaryCoeff31 M ad p (q₁ + q₂) q₃ q₄ z r i j l s t B₁ e h).val
  let T₂ := koszulSign k (q₁ - 1) •
    (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + q₃) q₄ z r i j m s t a B₂ h).val
  let T₃ := koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) •
    (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + q₄) z r i l m s t a c B₃).val)
  show ordinary k I from -V₁ + T₁ - V₂ + T₂ - V₃ + T₃ - V₄

theorem originalPrismNativeQuaternaryInputRow_decode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let h₀ := MatrixBar.encode h
    let da := (M.reduced (time m t) (time s t)).d q₁ a
    let dc := (M.reduced (time l t) (time m t)).d q₂ c
    let de := (M.reduced (time j t) (time l t)).d q₃ e
    let dh := (M.reduced (time i t) (time j t)).d q₄ h
    decode k T (originalPrismQuaternaryInputRow31 ad F i j l m s a₀ c₀ e₀ h₀
      (MatrixBar.encode da) (MatrixBar.encode dc) (MatrixBar.encode de) (MatrixBar.encode dh)) = originalPrismNativeQuaternaryInputRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h := by
  intro M F a₀ c₀ e₀ h₀ da dc de dh
  let D := source ad
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
  let B₁ := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ l m s t a c
  let B₂ := originalPrismNativeSignedMiddleProduct31 M q₂ q₃ j l m t c e
  let B₃ := originalPrismNativeSignedMiddleProduct31 M q₃ q₄ i j l t e h
  let V₁ := (originalPrismNativeQuaternaryCoeff31 M ad p (q₁ + 1) q₂ q₃ q₄ z r i j l m s t da c e h).val
  let V₂ := decode k T (DiagonalBar.Prism.ev F s [(Pa, m), (MatrixBar.encode dc, l), (e₀, j), (h₀, i)])
  let V₃ := decode k T (DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (MatrixBar.encode de, j), (h₀, i)])
  let V₄ := koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (koszulSign k (q₃ - 1) •
    (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ (q₄ + 1) z r i j l m s t a c e dh).val))
  let T₁ := (originalPrismNativeTernaryCoeff31 M ad p (q₁ + q₂) q₃ q₄ z r i j l s t B₁ e h).val
  let T₂ := koszulSign k (q₁ - 1) •
    (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + q₃) q₄ z r i j m s t a B₂ h).val
  let T₃ := koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) •
    (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + q₄) z r i l m s t a c B₃).val)
  let A1 := DiagonalBar.Prism.ev F s [(MatrixBar.encode da, m), (c₀, l), (e₀, j), (h₀, i)]
  let A2 := DiagonalBar.Prism.ev F s [(Pa, m), (MatrixBar.encode dc, l), (e₀, j), (h₀, i)]
  let A3 := DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (MatrixBar.encode de, j), (h₀, i)]
  let A4 := DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (MatrixBar.encode dh, i)]
  let R1 := DiagonalBar.Prism.ev F s [(D.mul Pa c₀, l), (e₀, j), (h₀, i)]
  let R2 := DiagonalBar.Prism.ev F s [(Pa, m), (D.mul Pc e₀, j), (h₀, i)]
  let R3 := DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.mul Pe h₀, i)]
  have h₁ : decode k T A1 = V₁ :=
    (originalPrismNativeQuaternaryCoeff_value31 M ad p (q₁ + 1) q₂ q₃ q₄ z r i j l m s t da c e h).symm
  have h₄ : decode k T A4 = V₄ := by
    have hNeg : decode k T (-A4) = -V₄ :=
      originalPrismNativeQuaternaryFourthDifferential_value31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    have hNeg' : -(decode k T A4) = -V₄ := by simpa only [map_neg] using hNeg
    simpa only [neg_neg] using congrArg (fun y : ordinary k I => -y) hNeg'
  have hM₁ : decode k T R1 = T₁ := originalPrismNativeQuaternary_firstMerge_value31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hM₂ : decode k T R2 = T₂ := originalPrismNativeQuaternary_secondMerge_value31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hM₃ : decode k T R3 = T₃ := originalPrismNativeQuaternary_thirdMerge_value31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  change decode k T (-A1 + R1 - A2 + R2 - A3 + R3 - A4) =
    -V₁ + T₁ - decode k T A2 + T₂ - decode k T A3 + T₃ - V₄
  simp only [map_neg, map_add, map_sub, h₁, h₄, hM₁, hM₂, hM₃]

#print axioms originalPrismNativeQuaternaryInputRowValue31
#print axioms originalPrismNativeQuaternaryInputRow_decode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
