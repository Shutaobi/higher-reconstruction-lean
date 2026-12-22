import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCocycleSummand31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPreviousRead31

/-! Split the one exact summand at coefficient zero and its successor.
The three pure shear replacements live at the earlier coefficient r,
not in the current constant-row merges at r+1. -/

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

theorem originalPrismNativeTernaryCocycleSummand_zero_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let W := twistOdd ad hx hw
    let n := p + q₁ + q₂ + q₃ - 2
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z 0 i j l m t a c e
    MatrixBar.encode (C.d n U) =
      originalPrismTernaryCurrentSummand31 ad W p (z.co 0) i j l m t a₀ c₀ e₀ := by
  intro M C W n a₀ c₀ e₀ U
  have h : MatrixBar.encode (C.d n U) =
      originalPrismTernaryCurrentSummand31 ad W p (z.co 0) i j l m t a₀ c₀ e₀ -
        DiagonalBar.Prism.previous
          (fun s => DiagonalBar.Prism.shifted W p (z.co s) m [(a₀, l), (c₀, j), (e₀, i)]) 0 :=
    originalPrismNativeTernaryCocycleSummand_encode31 ad hx hw p q₁ q₂ q₃ z 0 i j l m t a c e
  simpa only [DiagonalBar.Prism.previous, sub_zero] using h

theorem originalPrismNativeTernaryCocycleSummand_succ_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let W := twistOdd ad hx hw
    let n := p + q₁ + q₂ + q₃ - 2
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let σ := koszulSign k (p + 1)
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    let U' := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z (r + 1) i j l m t a c e
    let E₁ := DiagonalBar.Prism.ev (z.co r) m [(W.shear m l a₀, l), (c₀, j), (e₀, i)]
    let E₂ := DiagonalBar.Prism.ev (z.co r) m
      [(parityX (MatrixBar.g (k := k) (T := T)) a₀, l), (W.shear l j c₀, j), (e₀, i)]
    let E₃ := DiagonalBar.Prism.ev (z.co r) m
      [(parityX (MatrixBar.g (k := k) (T := T)) a₀, l), (parityX (MatrixBar.g (k := k) (T := T)) c₀, j), (W.shear j i e₀, i)]
    MatrixBar.encode (C.d n U') =
      originalPrismTernaryCurrentSummand31 ad W p (z.co (r + 1)) i j l m t a₀ c₀ e₀ -
        (W.shear m i (MatrixBar.encode U) + σ • (E₁ + E₂ + E₃)) := by
  intro M C W n a₀ c₀ e₀ σ U U' E₁ E₂ E₃
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
  let f := fun s => DiagonalBar.Prism.shifted W p (z.co s) m w
  have hCurrent : MatrixBar.encode (C.d n U') =
      originalPrismTernaryCurrentSummand31 ad W p (z.co (r + 1)) i j l m t a₀ c₀ e₀ -
        DiagonalBar.Prism.previous f (r + 1) :=
    originalPrismNativeTernaryCocycleSummand_encode31 ad hx hw p q₁ q₂ q₃ z (r + 1) i j l m t a c e
  have hPrevious : DiagonalBar.Prism.previous f (r + 1) =
      W.shear m i (MatrixBar.encode U) + σ • (E₁ + E₂ + E₃) :=
    originalPrismNativeTernaryPrevious_succ31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  exact hCurrent.trans (congrArg (fun y : MatrixBar.L k T =>
    originalPrismTernaryCurrentSummand31 ad W p (z.co (r + 1)) i j l m t a₀ c₀ e₀ - y) hPrevious)

#print axioms originalPrismNativeTernaryCocycleSummand_zero_encode31
#print axioms originalPrismNativeTernaryCocycleSummand_succ_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
