import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! Coefficient support for the one fixed actual binary input, and the
two literal sheared replacements. The bound is pointwise in the pair. -/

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

theorem originalPrismNativeBinaryShearTerms_finite31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let W := twistOdd ad hx hw
    let g₀ := MatrixBar.g (k := k) (T := T)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.ev (z.co r) l [(a₀, j), (c₀, i)] = 0 ∧
      DiagonalBar.Prism.ev (z.co r) l [(W.shear l j a₀, j), (c₀, i)] = 0 ∧
      DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (W.shear j i c₀, i)] = 0 := by
  intro W g₀ a₀ c₀
  obtain ⟨n₀, h₀⟩ := z.finite l [(a₀, j), (c₀, i)]
  obtain ⟨n₁, h₁⟩ := z.finite l [(W.shear l j a₀, j), (c₀, i)]
  obtain ⟨n₂, h₂⟩ := z.finite l [(parityX g₀ a₀, j), (W.shear j i c₀, i)]
  refine ⟨max n₀ (max n₁ n₂), ?_⟩
  intro r hr
  have hTail : max n₁ n₂ ≤ r := (Nat.le_max_right n₀ (max n₁ n₂)).trans hr
  exact ⟨h₀ r ((Nat.le_max_left n₀ (max n₁ n₂)).trans hr),
    h₁ r ((Nat.le_max_left n₁ n₂).trans hTail),
    h₂ r ((Nat.le_max_right n₁ n₂).trans hTail)⟩

#print axioms originalPrismNativeBinaryShearTerms_finite31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
