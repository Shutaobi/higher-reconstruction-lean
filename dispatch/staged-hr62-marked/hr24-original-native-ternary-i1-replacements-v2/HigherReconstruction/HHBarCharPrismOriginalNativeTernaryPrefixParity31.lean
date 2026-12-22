import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCoeff31

/-! The two genuine surviving prefix parities on the literal ternary
coefficient. The second prefix preserves two independent suspended
signs in order, in the same actual field Hom. -/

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

private theorem originalPrismTernaryTwoScalars_value31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (s₁ s₂ : k) (a c e : MatrixBar.L k T) :
    decode k T (DiagonalBar.Prism.ev (z.co r) m [(s₁ • a, l), (s₂ • c, j), (e, i)]) =
      s₁ • (s₂ • decode k T (DiagonalBar.Prism.ev (z.co r) m [(a, l), (c, j), (e, i)])) := by
  let F := z.co r
  have hEv (u v w : MatrixBar.L k T) :
      DiagonalBar.Prism.ev F m [(u, l), (v, j), (w, i)] =
        (F m [l, j, i]) (BarTriangular.letter u * (BarTriangular.letter v * BarTriangular.letter w)) := by
    change (F m [l, j, i]) (BarTriangular.letter u * (BarTriangular.letter v *
      (BarTriangular.letter w * (1 : DiagonalBar.V k (Index k T))))) = _
    rw [mul_one]
  change decode k T (DiagonalBar.Prism.ev F m [(s₁ • a, l), (s₂ • c, j), (e, i)]) =
    s₁ • (s₂ • decode k T (DiagonalBar.Prism.ev F m [(a, l), (c, j), (e, i)]))
  simp only [hEv, map_smul, smul_mul_assoc, mul_smul_comm]
  exact smul_comm s₂ s₁ _

theorem originalPrismNativeTernaryCoeff_prefixOne_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    decode k T (DiagonalBar.Prism.ev (z.co r) m
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
        (MatrixBar.encode c, j), (MatrixBar.encode e, i)]) =
      koszulSign k (q₁ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val := by
  have ha : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q₁ - 1) (MatrixBar.encode a) := by
    intro y hy
    change y.1 - 1 = q₁ - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)
  rw [parityX_grade ha, originalPrismNativeTernaryCoeff_value31]
  simpa only [one_smul] using originalPrismTernaryTwoScalars_value31 ad p z r i j l m
    (koszulSign k (q₁ - 1)) (1 : k) (MatrixBar.encode a) (MatrixBar.encode c) (MatrixBar.encode e)

theorem originalPrismNativeTernaryCoeff_prefixTwo_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    decode k T (DiagonalBar.Prism.ev (z.co r) m
      [(parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), l),
        (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode c), j), (MatrixBar.encode e, i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val) := by
  have hLetter (q : ℤ) (v : space k T q) :
      DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q - 1) (MatrixBar.encode v) := by
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous v hy)
  rw [parityX_grade (hLetter q₁ a), parityX_grade (hLetter q₂ c), originalPrismNativeTernaryCoeff_value31]
  exact originalPrismTernaryTwoScalars_value31 ad p z r i j l m
    (koszulSign k (q₁ - 1)) (koszulSign k (q₂ - 1))
    (MatrixBar.encode a) (MatrixBar.encode c) (MatrixBar.encode e)

#print axioms originalPrismNativeTernaryCoeff_prefixOne_value31
#print axioms originalPrismNativeTernaryCoeff_prefixTwo_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
