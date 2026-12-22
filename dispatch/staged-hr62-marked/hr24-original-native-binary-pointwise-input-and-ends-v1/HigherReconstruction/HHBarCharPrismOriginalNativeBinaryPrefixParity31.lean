import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryCoeff31

/-! On the original binary input, the first-letter parity is precisely
the suspended sign (q₁−1) before the same native evaluation. -/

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

theorem originalPrismNativeBinaryCoeff_prefixParity_value31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    decode k T (DiagonalBar.Prism.ev (z.co r) l
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), j), (MatrixBar.encode c, i)]) =
      koszulSign k (q₁ - 1) • (originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c).val := by
  let g₀ := MatrixBar.g (k := k) (T := T)
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let τ := koszulSign k (q₁ - 1)
  let F := z.co r
  have hGr : DiagonalBar.Grade g₀ (q₁ - 1) a₀ := by
    intro y hy
    change y.1 - 1 = q₁ - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)
  have hSign : parityX g₀ a₀ = τ • a₀ := parityX_grade hGr
  have hEv (y v : MatrixBar.L k T) :
      DiagonalBar.Prism.ev F l [(y, j), (v, i)] =
        (F l [j, i]) (BarTriangular.letter y * BarTriangular.letter v) := by
    change (F l [j, i]) (BarTriangular.letter y *
        (BarTriangular.letter v * (1 : DiagonalBar.V k (Index k T)))) = _
    rw [mul_one]
  change decode k T (DiagonalBar.Prism.ev F l [(parityX g₀ a₀, j), (c₀, i)]) =
    τ • (originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c).val
  rw [originalPrismNativeBinaryCoeff_value31]
  change decode k T (DiagonalBar.Prism.ev F l [(parityX g₀ a₀, j), (c₀, i)]) =
    τ • decode k T (DiagonalBar.Prism.ev F l [(a₀, j), (c₀, i)])
  simp only [hSign, hEv, map_smul, smul_mul_assoc]

#print axioms originalPrismNativeBinaryCoeff_prefixParity_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
