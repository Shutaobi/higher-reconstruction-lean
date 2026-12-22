import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryPreviousSupport31

/-! On the same fixed native ternary input, move exactly one factor
of t out of the finite weighted previous sequence. The lower endpoint
is previous 0 = 0; the upper endpoint is killed at N ≥ K+1, not K. -/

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

theorem originalPrismNativeTernaryPrevious_weighted31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    let f := fun r => DiagonalBar.Prism.shifted W p (z.co r) m w
    ∃ K : ℕ, ∀ N ≥ K + 1,
      (∑ r ∈ Finset.range N, t ^ r • DiagonalBar.Prism.previous f r) =
        t • (∑ r ∈ Finset.range N, t ^ r • f r) := by
  intro W w f
  have hSupport : ∃ K : ℕ, (∀ r ≥ K, f r = 0) ∧
      (∀ N ≥ K + 1, DiagonalBar.Prism.previous f N = 0) :=
    originalPrismNativeTernaryShiftedPrevious_support31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e
  obtain ⟨K, hK⟩ := hSupport
  refine ⟨K, ?_⟩
  intro N hN
  have hEnd : DiagonalBar.Prism.previous f N = 0 := hK.2 N hN
  calc
    _ = ∑ r ∈ Finset.range (N + 1), t ^ r • DiagonalBar.Prism.previous f r := by
      rw [Finset.sum_range_succ, hEnd, smul_zero, add_zero]
    _ = ∑ r ∈ Finset.range N, t ^ (r + 1) • f r := by
      rw [Finset.sum_range_succ']
      simp [DiagonalBar.Prism.previous]
    _ = _ := by simp only [pow_succ', mul_smul, Finset.smul_sum]

#print axioms originalPrismNativeTernaryPrevious_weighted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
