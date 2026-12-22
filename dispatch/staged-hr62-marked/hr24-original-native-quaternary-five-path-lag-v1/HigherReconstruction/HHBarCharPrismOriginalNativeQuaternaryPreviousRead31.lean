import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryCoeff31

/-! The exact original four-word one-step lag. At r+1 it reads the
output shear at r plus the common sign times the four ordered
replacement values at r. The cocycle subtracts this previous term. -/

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

theorem originalPrismNativeQuaternaryPrevious_succ31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let σ := koszulSign k (p + 1)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let h₀ := MatrixBar.encode h
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, m), (c₀, l), (e₀, j), (h₀, i)]
    let F := z.co r
    let U := originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    let E₁ := DiagonalBar.Prism.ev F s [(W.shear s m a₀, m), (c₀, l), (e₀, j), (h₀, i)]
    let E₂ := DiagonalBar.Prism.ev F s [(parityX (MatrixBar.g (k := k) (T := T)) a₀, m), (W.shear m l c₀, l), (e₀, j), (h₀, i)]
    let E₃ := DiagonalBar.Prism.ev F s [(parityX (MatrixBar.g (k := k) (T := T)) a₀, m), (parityX (MatrixBar.g (k := k) (T := T)) c₀, l), (W.shear l j e₀, j), (h₀, i)]
    let E₄ := DiagonalBar.Prism.ev F s [(parityX (MatrixBar.g (k := k) (T := T)) a₀, m), (parityX (MatrixBar.g (k := k) (T := T)) c₀, l), (parityX (MatrixBar.g (k := k) (T := T)) e₀, j), (W.shear j i h₀, i)]
    DiagonalBar.Prism.previous (fun d => DiagonalBar.Prism.shifted W p (z.co d) s w) (r + 1) =
      W.shear s i (MatrixBar.encode U) + σ • (E₁ + E₂ + E₃ + E₄) := by
  intro M W σ a₀ c₀ e₀ h₀ w F U E₁ E₂ E₃ E₄
  have hU : MatrixBar.encode U = DiagonalBar.Prism.ev F s w :=
    originalPrismNativeQuaternaryCoeff_encode31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hInside : DiagonalBar.Prism.inside W true s (DiagonalBar.Prism.ev F s) w = -E₁ - E₂ - E₃ - E₄ := by
    change DiagonalBar.Prism.inside W true s (DiagonalBar.Prism.ev F s) [(a₀, m), (c₀, l), (e₀, j), (h₀, i)] = _
    simp [DiagonalBar.Prism.inside, E₁, E₂, E₃, E₄, sub_eq_add_neg, add_assoc]
  change W.shear s i (DiagonalBar.Prism.ev F s w) -
    σ • DiagonalBar.Prism.inside W true s (DiagonalBar.Prism.ev F s) w = _
  rw [hInside, hU]
  simp only [smul_sub, smul_neg, smul_add]
  abel

#print axioms originalPrismNativeQuaternaryPrevious_succ31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
