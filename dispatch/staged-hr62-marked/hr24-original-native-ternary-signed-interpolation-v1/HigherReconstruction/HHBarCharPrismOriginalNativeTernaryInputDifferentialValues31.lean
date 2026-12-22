import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPrefixParity31

/-! Each actual d_t input replacement lands in the same original
native Hom with the right degree. The signed-prefix values use the
original two prefix parities, not any endpoint θ sign. -/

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

theorem originalPrismNativeTernaryInputDifferential_values31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
    let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
    let da := (M.reduced (time l t) (time m t)).d q₁ a
    let dc := (M.reduced (time j t) (time l t)).d q₂ c
    let de := (M.reduced (time i t) (time j t)).d q₃ e
    (decode k T (DiagonalBar.Prism.ev F m [(MatrixBar.encode da, l), (c₀, j), (e₀, i)]) =
      (originalPrismNativeTernaryCoeff31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t da c e).val) ∧
    (decode k T (DiagonalBar.Prism.ev F m [(Pa, l), (MatrixBar.encode dc, j), (e₀, i)]) =
      koszulSign k (q₁ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a dc e).val) ∧
    (decode k T (DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (MatrixBar.encode de, i)]) =
      koszulSign k (q₁ - 1) • (koszulSign k (q₂ - 1) •
        (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c de).val)) := by
  intro M F a₀ c₀ e₀ Pa Pc da dc de
  exact ⟨(originalPrismNativeTernaryCoeff_value31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t da c e).symm,
    originalPrismNativeTernaryCoeff_prefixOne_value31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a dc e,
    originalPrismNativeTernaryCoeff_prefixTwo_value31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c de⟩

#print axioms originalPrismNativeTernaryInputDifferential_values31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
