import HigherReconstruction.HHBarCharPrismOriginalSingletonSignedBalance31
import HigherReconstruction.HHBarCharPrismOriginalSingletonPrevious31

/-! Weight and sum the exact existing original singleton equation, not an arbitrary one-colour substitute. -/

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


/-- Sum exactly the original signed singleton row, with the previous
term moved to the left at the same range N. -/
theorem originalPrismSingletonWeightedSignedBalance31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (a : MatrixBar.L k T) :
    let D₀ := source ad
    let σ := koszulSign k (p + 1);
    (∑ n ∈ Finset.range N, t ^ n • D₀.d (DiagonalBar.Prism.ev (z.co n) j [(a, i)])) +
      (∑ r ∈ Finset.range N, t ^ r • DiagonalBar.Prism.previous
        (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r) =
      -(σ • originalPrismSingletonWeighted31 ad p z N i j t (D₀.d a)) +
        σ • (∑ n ∈ Finset.range N,
          t ^ n • DiagonalBar.Prism.front D₀ p (z.co n) [(a, i)]) -
        (∑ n ∈ Finset.range N,
          t ^ n • DiagonalBar.Prism.back D₀ (z.co n) j [(a, i)]) := by
  intro D₀ σ
  let D₁ := fun n => D₀.d (DiagonalBar.Prism.ev (z.co n) j [(a, i)])
  let P₁ := fun r => DiagonalBar.Prism.previous
    (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r
  let I₁ := fun n => DiagonalBar.Prism.ev (z.co n) j [(D₀.d a, i)]
  let F₁ := fun n => DiagonalBar.Prism.front D₀ p (z.co n) [(a, i)]
  let B₁ := fun n => DiagonalBar.Prism.back D₀ (z.co n) j [(a, i)]
  have hRow (n : ℕ) : D₁ n + P₁ n = -(σ • I₁ n) + σ • F₁ n - B₁ n := by
    have hInside : DiagonalBar.Prism.inside W false j (DiagonalBar.Prism.ev (z.co n) j)
        [(a, i)] = -I₁ n := by
      change DiagonalBar.Prism.inside W false j (DiagonalBar.Prism.ev (z.co n) j) [(a, i)] =
        -DiagonalBar.Prism.ev (z.co n) j [((source ad).d a, i)]
      simp [DiagonalBar.Prism.inside]
    have hSigned := z.cocycle j [(a, i)] n
    change D₁ n = σ • DiagonalBar.Prism.inside W false j
      (DiagonalBar.Prism.ev (z.co n) j) [(a, i)] + σ • F₁ n - B₁ n - P₁ n at hSigned
    rw [hInside, smul_neg] at hSigned
    exact (congrArg (fun x : MatrixBar.L k T => x + P₁ n) hSigned).trans
      (sub_add_cancel _ _)
  have hSign (F : ℕ → MatrixBar.L k T) :
      (∑ n ∈ Finset.range N, t ^ n • (σ • F n)) =
        σ • (∑ n ∈ Finset.range N, t ^ n • F n) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun n _ => smul_comm (t ^ n) σ (F n))
  calc
    _ = ∑ n ∈ Finset.range N, t ^ n • (D₁ n + P₁ n) := by
      change (∑ n ∈ Finset.range N, t ^ n • D₁ n) +
        (∑ r ∈ Finset.range N, t ^ r • P₁ r) = _
      simp only [smul_add, Finset.sum_add_distrib]
    _ = ∑ n ∈ Finset.range N, t ^ n • (-(σ • I₁ n) + σ • F₁ n - B₁ n) :=
      Finset.sum_congr rfl (fun n _ => congrArg (fun x : MatrixBar.L k T => t ^ n • x) (hRow n))
    _ = -(∑ n ∈ Finset.range N, t ^ n • (σ • I₁ n)) +
        (∑ n ∈ Finset.range N, t ^ n • (σ • F₁ n)) -
        (∑ n ∈ Finset.range N, t ^ n • B₁ n) := by
      simp only [smul_sub, smul_add, smul_neg, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ = _ := congrArg₂ (fun x y : MatrixBar.L k T =>
      -x + y - ∑ n ∈ Finset.range N, t ^ n • B₁ n) (hSign I₁) (hSign F₁)

#print axioms originalPrismSingletonWeightedSignedBalance31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
