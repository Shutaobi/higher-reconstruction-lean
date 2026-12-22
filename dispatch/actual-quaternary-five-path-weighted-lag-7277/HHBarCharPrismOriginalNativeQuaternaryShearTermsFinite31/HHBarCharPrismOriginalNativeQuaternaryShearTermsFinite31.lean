import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! One fixed original four-arrow word and its four actual pure shear
replacements. All five coefficient streams have one pointwise cutoff. -/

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

theorem originalPrismNativeQuaternaryShearTerms_finite31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let W := twistOdd ad hx hw
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let h₀ := MatrixBar.encode h
    let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
    let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
    let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
    let w₀ : DiagonalBar.Prism.Path k (Index k T) := [(a₀, m), (c₀, l), (e₀, j), (h₀, i)]
    let w₁ : DiagonalBar.Prism.Path k (Index k T) := [(W.shear s m a₀, m), (c₀, l), (e₀, j), (h₀, i)]
    let w₂ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, m), (W.shear m l c₀, l), (e₀, j), (h₀, i)]
    let w₃ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, m), (Pc, l), (W.shear l j e₀, j), (h₀, i)]
    let w₄ : DiagonalBar.Prism.Path k (Index k T) := [(Pa, m), (Pc, l), (Pe, j), (W.shear j i h₀, i)]
    ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.ev (z.co r) s w₀ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₁ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₂ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₃ = 0 ∧
      DiagonalBar.Prism.ev (z.co r) s w₄ = 0 := by
  intro W a₀ c₀ e₀ h₀ Pa Pc Pe w₀ w₁ w₂ w₃ w₄
  obtain ⟨K₀, h₀⟩ := z.finite s w₀
  obtain ⟨K₁, h₁⟩ := z.finite s w₁
  obtain ⟨K₂, h₂⟩ := z.finite s w₂
  obtain ⟨K₃, h₃⟩ := z.finite s w₃
  obtain ⟨K₄, h₄⟩ := z.finite s w₄
  refine ⟨max K₀ (max K₁ (max K₂ (max K₃ K₄))), ?_⟩
  intro r hr
  have h₁₂₃₄ : max K₁ (max K₂ (max K₃ K₄)) ≤ r := (Nat.le_max_right K₀ _).trans hr
  have h₂₃₄ : max K₂ (max K₃ K₄) ≤ r := (Nat.le_max_right K₁ _).trans h₁₂₃₄
  have h₃₄ : max K₃ K₄ ≤ r := (Nat.le_max_right K₂ _).trans h₂₃₄
  exact ⟨h₀ r ((Nat.le_max_left K₀ _).trans hr),
    h₁ r ((Nat.le_max_left K₁ _).trans h₁₂₃₄),
    h₂ r ((Nat.le_max_left K₂ _).trans h₂₃₄),
    h₃ r ((Nat.le_max_left K₃ K₄).trans h₃₄),
    h₄ r ((Nat.le_max_right K₃ K₄).trans h₃₄)⟩

#print axioms originalPrismNativeQuaternaryShearTerms_finite31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
