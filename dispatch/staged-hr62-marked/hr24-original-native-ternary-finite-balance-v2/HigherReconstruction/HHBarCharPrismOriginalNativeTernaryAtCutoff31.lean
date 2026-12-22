import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryWeightedLagBalance31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPreviousWeight31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryEndpointSupport31

/-! The actual same-native weighted ternary balance after the one-step
lag is killed. Enlarge the pointwise bound to retain the independent
two original endpoint support bounds. No completion or uniform cutoff. -/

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

theorem originalPrismNativeTernary_atCutoff31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    let _f := fun s => DiagonalBar.Prism.shifted W p (z.co s) m w
    let Q := fun r => originalPrismNativeTernaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
    let A := fun r => (originalPrismNativeTernaryFront31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val
    let B := fun r => (originalPrismNativeTernaryBack31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val
    ∃ K : ℕ, (∀ r ≥ K, A r = 0 ∧ B r = 0) ∧
      ∀ N ≥ K + 1,
        (C.d n (originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e)).val = (∑ r ∈ Finset.range N, t ^ r • Q r) := by
  intro M C n W w f Q A B
  have hE : ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.front (source ad) p (z.co r) w = 0 ∧
      DiagonalBar.Prism.back (source ad) (z.co r) m w = 0 :=
    originalPrismNativeTernaryEndpoints_support31 M ad p q₁ q₂ q₃ z i j l m t a c e
  have hL : ∃ K : ℕ, ∀ N ≥ K + 1,
      (∑ r ∈ Finset.range N, t ^ r • (DiagonalBar.Prism.previous f r)) = t • (∑ r ∈ Finset.range N, t ^ r • f r) :=
    originalPrismNativeTernaryPrevious_weighted31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e
  obtain ⟨Kₑ, hKₑ⟩ := hE
  obtain ⟨Kₗ, hKₗ⟩ := hL
  refine ⟨max Kₗ Kₑ, ?_, ?_⟩
  · intro r hr
    obtain ⟨hF, hB⟩ := hKₑ r ((Nat.le_max_right Kₗ Kₑ).trans hr)
    have hFront : decode k T (DiagonalBar.Prism.front (source ad) p (z.co r) w) = A r :=
      originalPrismNativeTernaryFront_read31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    have hBack : decode k T (DiagonalBar.Prism.back (source ad) (z.co r) m w) = B r :=
      originalPrismNativeTernaryBack_read31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    exact ⟨hFront.symm.trans (by rw [hF, map_zero]), hBack.symm.trans (by rw [hB, map_zero])⟩
  · intro N hN
    have hBound : Kₗ + 1 ≤ N := (Nat.succ_le_succ (Nat.le_max_left Kₗ Kₑ)).trans hN
    have hLag : (∑ r ∈ Finset.range N, t ^ r • decode k T (DiagonalBar.Prism.previous f r)) = t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) := by
      simpa only [map_sum, map_smul] using congrArg (decode k T) (hKₗ N hBound)
    have hWeighted : (C.d n (originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e)).val =
        (∑ r ∈ Finset.range N, t ^ r • Q r) -
          (∑ r ∈ Finset.range N, t ^ r • decode k T (DiagonalBar.Prism.previous f r)) +
          t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) :=
      originalPrismNativeTernaryWeighted_lagBalance31 ad hx hw p q₁ q₂ q₃ z N i j l m t a c e
    rw [hWeighted, hLag, sub_add_cancel]

#print axioms originalPrismNativeTernary_atCutoff31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
