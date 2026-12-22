import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! Pointwise support of the four actual ternary paths: the selected
original word and its three pure shear replacements. The bound comes
after the fixed native tuple, not before the choice of arrows. -/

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

theorem originalPrismNativeTernaryShearTerms_finite31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let W := twistOdd ad hx hw
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
    let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
    let w₀ : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
    let w₁ : DiagonalBar.Prism.Path k (Index k T) := [(W.shear m l a₀, l), (c₀, j), (e₀, i)]
    let w₂ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, l), (W.shear l j c₀, j), (e₀, i)]
    let w₃ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, l), (Pc, j), (W.shear j i e₀, i)]
    ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.ev (z.co r) m w₀ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) m w₁ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) m w₂ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) m w₃ = 0 := by
  intro W a₀ c₀ e₀ Pa Pc w₀ w₁ w₂ w₃
  obtain ⟨K₀, h₀⟩ := z.finite m w₀
  obtain ⟨K₁, h₁⟩ := z.finite m w₁
  obtain ⟨K₂, h₂⟩ := z.finite m w₂
  obtain ⟨K₃, h₃⟩ := z.finite m w₃
  refine ⟨max K₀ (max K₁ (max K₂ K₃)), ?_⟩
  intro r hr
  have h₁₂₃ : max K₁ (max K₂ K₃) ≤ r := (Nat.le_max_right K₀ _).trans hr
  have h₂₃ : max K₂ K₃ ≤ r := (Nat.le_max_right K₁ _).trans h₁₂₃
  exact ⟨h₀ r ((Nat.le_max_left K₀ _).trans hr),
    h₁ r ((Nat.le_max_left K₁ _).trans h₁₂₃),
    h₂ r ((Nat.le_max_left K₂ K₃).trans h₂₃),
    h₃ r ((Nat.le_max_right K₂ K₃).trans h₂₃)⟩

#print axioms originalPrismNativeTernaryShearTerms_finite31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
