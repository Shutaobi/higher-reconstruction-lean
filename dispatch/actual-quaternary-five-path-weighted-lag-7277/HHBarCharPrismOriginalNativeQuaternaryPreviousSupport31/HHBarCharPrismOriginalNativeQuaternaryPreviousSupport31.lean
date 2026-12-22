import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryShearTermsFinite31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryPreviousRead31

/-! On the same original fixed four-arrow tuple, shifted is zero at
and beyond its five-path bound K, and previous at K+1 and beyond. -/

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

theorem originalPrismNativeQuaternaryShiftedPrevious_support31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) :=
      [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
    let f := fun r => DiagonalBar.Prism.shifted W p (z.co r) s w
    ∃ K : ℕ, (∀ r ≥ K, f r = 0) ∧
      (∀ N ≥ K + 1, DiagonalBar.Prism.previous f N = 0) := by
  intro W w f
  let M := deform ad hx hw
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let h₀ := MatrixBar.encode h
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
  let w₁ : DiagonalBar.Prism.Path k (Index k T) := [(W.shear s m a₀, m), (c₀, l), (e₀, j), (h₀, i)]
  let w₂ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, m), (W.shear m l c₀, l), (e₀, j), (h₀, i)]
  let w₃ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, m), (Pc, l), (W.shear l j e₀, j), (h₀, i)]
  let w₄ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, m), (Pc, l), (Pe, j), (W.shear j i h₀, i)]
  have hSupport : ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.ev (z.co r) s w = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₁ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₂ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₃ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₄ = 0 :=
    originalPrismNativeQuaternaryShearTerms_finite31 ad hx hw p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  obtain ⟨K, hK⟩ := hSupport
  have hAtSucc (r : ℕ) (hr : K ≤ r) : DiagonalBar.Prism.previous f (r + 1) = 0 := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hK r hr
    let U := originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    have hU : MatrixBar.encode U = DiagonalBar.Prism.ev (z.co r) s w :=
      originalPrismNativeQuaternaryCoeff_encode31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    have hS : W.shear s i (MatrixBar.encode U) = 0 := by
      calc
        _ = W.shear s i 0 := congrArg (W.shear s i) (hU.trans h₀)
        _ = 0 := by simp [DiagonalBar.Prism.Odd.shear]
    have hRead : DiagonalBar.Prism.previous f (r + 1) =
        W.shear s i (MatrixBar.encode U) + koszulSign k (p + 1) •
          (DiagonalBar.Prism.ev (z.co r) s w₁ + DiagonalBar.Prism.ev (z.co r) s w₂ +
            DiagonalBar.Prism.ev (z.co r) s w₃ + DiagonalBar.Prism.ev (z.co r) s w₄) :=
      originalPrismNativeQuaternaryPrevious_succ31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    simpa only [hS, h₁, h₂, h₃, h₄, add_zero, smul_zero] using hRead
  refine ⟨K, fun r hr => hAtSucc r hr, ?_⟩
  intro N hN
  cases N with
  | zero => rfl
  | succ r => exact hAtSucc r (Nat.le_of_succ_le_succ hN)

#print axioms originalPrismNativeQuaternaryShiftedPrevious_support31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
