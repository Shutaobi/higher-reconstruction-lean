import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPresentation

/-! The exact finite previous-coefficient recombination for the same original singleton. The shifted sum has one extra index, deliberately. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v w
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


private theorem originalPrism_weighted_previous_range31 {L₀ : Type w} [AddCommMonoid L₀]
    [Module k L₀] (t : k) (N : ℕ) (f : ℕ → L₀) :
    (∑ r ∈ Finset.range (N + 1), t ^ r • DiagonalBar.Prism.previous f r) =
      t • (∑ n ∈ Finset.range N, t ^ n • f n) := by
  calc
    _ = ∑ n ∈ Finset.range N, t ^ (n + 1) • f n := by
      rw [Finset.sum_range_succ']
      simp [DiagonalBar.Prism.previous]
    _ = _ := by simp only [pow_succ', mul_smul, Finset.smul_sum]

variable [CharZero k]

def originalPrismSingletonWeighted31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (a : MatrixBar.L k T) : MatrixBar.L k T :=
  ∑ n ∈ Finset.range N, t ^ n • DiagonalBar.Prism.ev (z.co n) j [(a, i)]

/-- The output and input shear terms come from exactly the same original
shifted family and the same literally reindexed previous coefficient. -/
theorem originalPrismSingletonPrevious_recombine31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (a : MatrixBar.L k T) :
    (∑ r ∈ Finset.range (N + 1),
      t ^ r • DiagonalBar.Prism.previous
        (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r) =
      t • W.shear j i (originalPrismSingletonWeighted31 ad p z N i j t a) +
        t • (koszulSign k (p + 1) •
          originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a)) := by
  let σ := koszulSign k (p + 1)
  let U := fun n => DiagonalBar.Prism.ev (z.co n) j [(a, i)]
  let V₀ := fun n => DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)]
  let S₀ : MatrixBar.L k T →ₗ[k] MatrixBar.L k T :=
    (source ad).mul (W.active j) -
      ((source ad).mul.flip (W.active i)).comp
        (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1)
  let f := fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]
  have hf (n : ℕ) : f n = S₀ (U n) + σ • V₀ n := by
    have hIn : DiagonalBar.Prism.inside W true j
        (DiagonalBar.Prism.ev (z.co n) j) [(a, i)] = -V₀ n := by
      change DiagonalBar.Prism.inside W true j (DiagonalBar.Prism.ev (z.co n) j) [(a, i)] =
        -DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)]
      simp [DiagonalBar.Prism.inside]
    calc
      _ = S₀ (U n) - σ • (-V₀ n) :=
        congrArg (fun c : MatrixBar.L k T => S₀ (U n) - σ • c) hIn
      _ = _ := by rw [smul_neg, sub_neg_eq_add]
  have hU : (∑ n ∈ Finset.range N, t ^ n • S₀ (U n)) =
      S₀ (originalPrismSingletonWeighted31 ad p z N i j t a) := by
    change (∑ n ∈ Finset.range N, t ^ n • S₀ (U n)) =
      S₀ (∑ n ∈ Finset.range N, t ^ n • U n)
    simp only [map_sum, map_smul]
  have hV : (∑ n ∈ Finset.range N, t ^ n • (σ • V₀ n)) =
      σ • originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a) := by
    change (∑ n ∈ Finset.range N, t ^ n • (σ • V₀ n)) =
      σ • (∑ n ∈ Finset.range N, t ^ n • V₀ n)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun n _ => smul_comm (t ^ n) σ (V₀ n))
  have hSum : (∑ n ∈ Finset.range N, t ^ n • f n) =
      S₀ (originalPrismSingletonWeighted31 ad p z N i j t a) +
        σ • originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a) := by
    calc
      _ = ∑ n ∈ Finset.range N, (t ^ n • S₀ (U n) + t ^ n • (σ • V₀ n)) :=
        Finset.sum_congr rfl (fun n _ =>
          (congrArg (fun c : MatrixBar.L k T => t ^ n • c) (hf n)).trans
            (smul_add (t ^ n) (S₀ (U n)) (σ • V₀ n)))
      _ = (∑ n ∈ Finset.range N, t ^ n • S₀ (U n)) +
          (∑ n ∈ Finset.range N, t ^ n • (σ • V₀ n)) := Finset.sum_add_distrib
      _ = _ := congrArg₂ (· + ·) hU hV
  calc
    _ = t • (∑ n ∈ Finset.range N, t ^ n • f n) :=
      originalPrism_weighted_previous_range31 t N f
    _ = t • (S₀ (originalPrismSingletonWeighted31 ad p z N i j t a) +
        σ • originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a)) :=
      congrArg (fun c : MatrixBar.L k T => t • c) hSum
    _ = _ := smul_add _ _ _

#print axioms originalPrismSingletonWeighted31
#print axioms originalPrismSingletonPrevious_recombine31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
