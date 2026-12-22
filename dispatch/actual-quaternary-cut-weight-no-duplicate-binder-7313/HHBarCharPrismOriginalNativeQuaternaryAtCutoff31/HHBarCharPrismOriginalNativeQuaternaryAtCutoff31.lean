import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryWeightedLagBalance31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryPreviousWeight31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryEndpointSupport31

/-! The original signed fixed-quadruple finite balance at the same
cutoff as its five-path lag, enlarged to retain the θ-endpoint bound. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismNativeQuaternary_atCutoff31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time s t)
    let n := p + q₁ + q₂ + q₃ + q₄ - 3
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
    let _f := fun r => DiagonalBar.Prism.shifted W p (z.co r) s w
    let Q := fun r => originalPrismNativeQuaternaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    let A := fun r => (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val
    let B := fun r => (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val
    ∃ K : ℕ, (∀ r ≥ K, A r = 0 ∧ B r = 0) ∧
      ∀ N ≥ K + 1, (C.d n (originalPrismNativeQuaternaryWeighted31 M ad p q₁ q₂ q₃ q₄ z N i j l m s t a c e h)).val = (∑ r ∈ Finset.range N, t ^ r • Q r) := by
  intro M C n W w f Q A B
  have hE : ∃ K : ℕ, ∀ r ≥ K, A r = 0 ∧ B r = 0 :=
    originalPrismNativeQuaternaryEndpoints_finite31 ad hx hw p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  have hL : ∃ K : ℕ, ∀ N ≥ K + 1,
      (∑ r ∈ Finset.range N, t ^ r • (DiagonalBar.Prism.previous f r)) = t • (∑ r ∈ Finset.range N, t ^ r • f r) :=
    originalPrismNativeQuaternaryPrevious_weighted31 ad hx hw p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  obtain ⟨Kₑ, hKₑ⟩ := hE
  obtain ⟨Kₗ, hKₗ⟩ := hL
  refine ⟨max Kₗ Kₑ, fun r hr => hKₑ r ((Nat.le_max_right Kₗ Kₑ).trans hr), ?_⟩
  intro N hN
  have hBound : Kₗ + 1 ≤ N := (Nat.succ_le_succ (Nat.le_max_left Kₗ Kₑ)).trans hN
  have hLag : (∑ r ∈ Finset.range N, t ^ r • decode k T (DiagonalBar.Prism.previous f r)) = t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) := by
    simpa only [map_sum, map_smul] using congrArg (decode k T) (hKₗ N hBound)
  have hWeighted : (C.d n (originalPrismNativeQuaternaryWeighted31 M ad p q₁ q₂ q₃ q₄ z N i j l m s t a c e h)).val = (∑ r ∈ Finset.range N, t ^ r • Q r) - (∑ r ∈ Finset.range N, t ^ r • decode k T (DiagonalBar.Prism.previous f r)) + t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) :=
    originalPrismNativeQuaternaryWeighted_lagBalance31 ad hx hw p q₁ q₂ q₃ q₄ z N i j l m s t a c e h
  rw [hWeighted, hLag, sub_add_cancel]

#print axioms originalPrismNativeQuaternary_atCutoff31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
