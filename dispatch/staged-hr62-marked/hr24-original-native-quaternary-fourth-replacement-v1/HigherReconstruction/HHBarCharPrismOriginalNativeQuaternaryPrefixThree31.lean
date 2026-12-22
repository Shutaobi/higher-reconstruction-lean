import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryCoeff31

/-! The exact three surviving prefixes of the four-arrow word. Move
the three scalar actions through the actual ordered tensor without
permuting any letters or merging any adjacent input. -/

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

private theorem originalPrismQuaternaryThreeScalars_value31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (s₁ s₂ s₃ : k) (a c e h : MatrixBar.L k T) :
    decode k T (DiagonalBar.Prism.ev (z.co r) s [(s₁ • a, m), (s₂ • c, l), (s₃ • e, j), (h, i)]) =
      s₁ • (s₂ • (s₃ • decode k T
        (DiagonalBar.Prism.ev (z.co r) s [(a, m), (c, l), (e, j), (h, i)]))) := by
  let F := z.co r
  have hEv (u v w y : MatrixBar.L k T) :
      DiagonalBar.Prism.ev F s [(u, m), (v, l), (w, j), (y, i)] =
        (F s [m, l, j, i]) (BarTriangular.letter u *
          (BarTriangular.letter v * (BarTriangular.letter w * BarTriangular.letter y))) := by
    change (F s [m, l, j, i]) (BarTriangular.letter u * (BarTriangular.letter v *
      (BarTriangular.letter w * (BarTriangular.letter y * (1 : DiagonalBar.V k (Index k T)))))) = _
    rw [mul_one]
  have hScalars (A B C H : DiagonalBar.V k (Index k T)) :
      (s₁ • A) * ((s₂ • B) * ((s₃ • C) * H)) =
        s₁ • (s₂ • (s₃ • (A * (B * (C * H))))) := by
    calc
      _ = s₁ • (A * ((s₂ • B) * ((s₃ • C) * H))) := smul_mul_assoc _ _ _
      _ = s₁ • (A * (s₂ • (B * ((s₃ • C) * H)))) :=
        congrArg (fun v : DiagonalBar.V k (Index k T) => s₁ • (A * v)) (smul_mul_assoc _ _ _)
      _ = s₁ • (s₂ • (A * (B * ((s₃ • C) * H)))) :=
        congrArg (fun v : DiagonalBar.V k (Index k T) => s₁ • v) (mul_smul_comm _ _ _)
      _ = s₁ • (s₂ • (A * (B * (s₃ • (C * H))))) :=
        congrArg (fun v : DiagonalBar.V k (Index k T) => s₁ • (s₂ • (A * (B * v)))) (smul_mul_assoc _ _ _)
      _ = s₁ • (s₂ • (A * (s₃ • (B * (C * H))))) :=
        congrArg (fun v : DiagonalBar.V k (Index k T) => s₁ • (s₂ • (A * v))) (mul_smul_comm _ _ _)
      _ = _ :=
        congrArg (fun v : DiagonalBar.V k (Index k T) => s₁ • (s₂ • v)) (mul_smul_comm _ _ _)
  change decode k T (DiagonalBar.Prism.ev F s [(s₁ • a, m), (s₂ • c, l), (s₃ • e, j), (h, i)]) =
    s₁ • (s₂ • (s₃ • decode k T (DiagonalBar.Prism.ev F s [(a, m), (c, l), (e, j), (h, i)])))
  simp only [hEv, map_smul, hScalars]

theorem originalPrismNativeQuaternaryCoeff_prefixThree_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    decode k T (DiagonalBar.Prism.ev (z.co r) s
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), m),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), l),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode e), j), (MatrixBar.encode h, i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) • (koszulSign k (q₃ - 1) •
        (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val)) := by
  have hLetter (q : ℤ) (v : space k T q) :
      DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q - 1) (MatrixBar.encode v) := by
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun d : ℤ => d - 1) (MatrixBar.homogeneous v hy)
  rw [parityX_grade (hLetter q₁ a), parityX_grade (hLetter q₂ c), parityX_grade (hLetter q₃ e),
    originalPrismNativeQuaternaryCoeff_value31]
  exact originalPrismQuaternaryThreeScalars_value31 ad p z r i j l m s
    (koszulSign k (q₁ - 1)) (koszulSign k (q₂ - 1)) (koszulSign k (q₃ - 1))
    (MatrixBar.encode a) (MatrixBar.encode c) (MatrixBar.encode e) (MatrixBar.encode h)

#print axioms originalPrismNativeQuaternaryCoeff_prefixThree_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
