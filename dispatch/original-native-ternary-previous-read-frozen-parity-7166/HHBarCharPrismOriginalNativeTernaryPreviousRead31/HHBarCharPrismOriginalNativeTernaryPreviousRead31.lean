import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCoeff31

/-! The exact one-step lag on the native original ternary word. The
zero previous coefficient is by the frozen definition. At r+1 it is
the output shear at r plus the three positive replacement values
with the common outer sign. The cocycle subtracts this coefficient.
No summation, support bound, or full ternary balance is asserted. -/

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

theorem originalPrismNativeTernaryPrevious_succ31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let σ := koszulSign k (p + 1)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
    let F := z.co r
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    let E₁ := DiagonalBar.Prism.ev F m [(W.shear m l a₀, l), (c₀, j), (e₀, i)]
    let E₂ := DiagonalBar.Prism.ev F m [(parityX (MatrixBar.g (k := k) (T := T)) a₀, l), (W.shear l j c₀, j), (e₀, i)]
    let E₃ := DiagonalBar.Prism.ev F m [(parityX (MatrixBar.g (k := k) (T := T)) a₀, l), (parityX (MatrixBar.g (k := k) (T := T)) c₀, j), (W.shear j i e₀, i)]
    DiagonalBar.Prism.previous (fun s => DiagonalBar.Prism.shifted W p (z.co s) m w) (r + 1) =
      W.shear m i (MatrixBar.encode U) + σ • (E₁ + E₂ + E₃) := by
  intro M W σ a₀ c₀ e₀ w F U E₁ E₂ E₃
  have hU : MatrixBar.encode U = DiagonalBar.Prism.ev F m w :=
    originalPrismNativeTernaryCoeff_encode31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  have hInside : DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) w =
      -E₁ - E₂ - E₃ := by
    change DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) [(a₀, l), (c₀, j), (e₀, i)] = _
    simp [DiagonalBar.Prism.inside, E₁, E₂, E₃, sub_eq_add_neg, add_assoc]
  change W.shear m i (DiagonalBar.Prism.ev F m w) -
    σ • DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) w = _
  rw [hInside, hU]
  simp only [smul_sub, smul_neg, smul_add]
  abel

#print axioms originalPrismNativeTernaryPrevious_succ31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
