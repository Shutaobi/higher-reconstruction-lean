import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCoeff31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPreviousRead31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryShearTermsFinite31

/-! The actual shifted sequence vanishes past the four-path cutoff on
the given original ternary tuple. Its previous sequence is instead
guaranteed zero from the next index. No differential is moved here. -/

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

theorem originalPrismNativeTernaryShiftedPrevious_support31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    let f := fun r => DiagonalBar.Prism.shifted W p (z.co r) m w
    ∃ K : ℕ, (∀ r ≥ K, f r = 0) ∧
      (∀ N ≥ K + 1, DiagonalBar.Prism.previous f N = 0) := by
  intro W w f
  let M := deform ad hx hw
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let w₁ : DiagonalBar.Prism.Path k (Index k T) := [(W.shear m l a₀, l), (c₀, j), (e₀, i)]
  let w₂ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, l), (W.shear l j c₀, j), (e₀, i)]
  let w₃ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, l), (Pc, j), (W.shear j i e₀, i)]
  have hSupport : ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.ev (z.co r) m w = 0 ∧
      DiagonalBar.Prism.ev (z.co r) m w₁ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) m w₂ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) m w₃ = 0 :=
    originalPrismNativeTernaryShearTerms_finite31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e
  obtain ⟨K, hK⟩ := hSupport
  have hAtSucc (r : ℕ) (hr : K ≤ r) : DiagonalBar.Prism.previous f (r + 1) = 0 := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hK r hr
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    have hU : MatrixBar.encode U = DiagonalBar.Prism.ev (z.co r) m w :=
      originalPrismNativeTernaryCoeff_encode31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    have hS : W.shear m i (MatrixBar.encode U) = 0 := by
      calc
        _ = W.shear m i 0 := congrArg (W.shear m i) (hU.trans h₀)
        _ = 0 := by simp [DiagonalBar.Prism.Odd.shear]
    have hRead : DiagonalBar.Prism.previous f (r + 1) =
        W.shear m i (MatrixBar.encode U) + koszulSign k (p + 1) •
          (DiagonalBar.Prism.ev (z.co r) m w₁ + DiagonalBar.Prism.ev (z.co r) m w₂ +
            DiagonalBar.Prism.ev (z.co r) m w₃) :=
      originalPrismNativeTernaryPrevious_succ31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
    simpa only [hS, h₁, h₂, h₃, add_zero, smul_zero] using hRead
  refine ⟨K, fun r hr => hAtSucc r hr, ?_⟩
  intro N hN
  cases N with
  | zero => rfl
  | succ r => exact hAtSucc r (Nat.le_of_succ_le_succ hN)

#print axioms originalPrismNativeTernaryShiftedPrevious_support31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
