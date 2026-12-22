import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPresentation

/-! Exact last previous coefficient for the same original singleton and
its sheared input. No global cutoff in the arity, input or deformation
parameter is asserted. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismSingletonPrevious_eventually_zero31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (i j : Bool) (a : MatrixBar.L k T) :
    ∃ K : ℕ, ∀ N ≥ K,
      DiagonalBar.Prism.previous
        (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) N = 0 := by
  obtain ⟨n₀, h₀⟩ := z.finite j [(a, i)]
  obtain ⟨n₁, h₁⟩ := z.finite j [(W.shear j i a, i)]
  refine ⟨max n₀ n₁ + 1, ?_⟩
  intro N hN
  cases N with
  | zero => rfl
  | succ n =>
    have hBound : max n₀ n₁ ≤ n := Nat.le_of_succ_le_succ hN
    have ha := h₀ n ((Nat.le_max_left n₀ n₁).trans hBound)
    have hb := h₁ n ((Nat.le_max_right n₀ n₁).trans hBound)
    have hInside : DiagonalBar.Prism.inside W true j
        (DiagonalBar.Prism.ev (z.co n) j) [(a, i)] = 0 := by
      simp [DiagonalBar.Prism.inside, hb]
    change DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)] = 0
    calc
      _ = W.shear j i 0 - koszulSign k (p + 1) • (0 : MatrixBar.L k T) :=
        congrArg₂ (· - ·) (congrArg (W.shear j i) ha)
          (congrArg (fun x : MatrixBar.L k T => koszulSign k (p + 1) • x) hInside)
      _ = _ := by simp [DiagonalBar.Prism.Odd.shear]

/-- At a sufficient cut the N+1 previous sum may use the same finite
range N as the current input terms. The cutoff only concerns this
singleton and this sheared singleton of the given z. -/
theorem originalPrismSingletonPrevious_alignCut31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (i j : Bool) (a : MatrixBar.L k T) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ t : k,
      (∑ r ∈ Finset.range (N + 1), t ^ r • DiagonalBar.Prism.previous
        (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r) =
        ∑ r ∈ Finset.range N, t ^ r • DiagonalBar.Prism.previous
          (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r := by
  obtain ⟨K, hK⟩ := originalPrismSingletonPrevious_eventually_zero31 ad p z i j a
  refine ⟨K, ?_⟩
  intro N hN t
  rw [Finset.sum_range_succ, hK N hN, smul_zero, add_zero]

#print axioms originalPrismSingletonPrevious_eventually_zero31
#print axioms originalPrismSingletonPrevious_alignCut31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
