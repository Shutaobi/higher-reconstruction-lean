import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPresentation

/-! The actual same-Relative singleton operation is linear in its original encoded input letter, also after the same finite weighting. -/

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


/-- For the same existing Relative z, only the original singleton input
varies. The codomain and the two Bool labels are unchanged. -/
def originalPrismSingletonInputLinear31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) : MatrixBar.L k T →ₗ[k] MatrixBar.L k T :=
  (z.co r j [i]).comp BarTriangular.letter

theorem originalPrismSingletonInputLinear_apply31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (a : MatrixBar.L k T) :
    originalPrismSingletonInputLinear31 ad p z r i j a =
      DiagonalBar.Prism.ev (z.co r) j [(a, i)] := by
  change (z.co r j [i]) (BarTriangular.letter a) =
    (z.co r j [i]) (BarTriangular.letter a * 1)
  rw [mul_one]

def originalPrismSingletonWeightedInputLinear31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) : MatrixBar.L k T →ₗ[k] MatrixBar.L k T :=
  ∑ n ∈ Finset.range N, t ^ n • originalPrismSingletonInputLinear31 ad p z n i j

theorem originalPrismSingletonWeightedInputLinear_apply31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (a : MatrixBar.L k T) :
    originalPrismSingletonWeightedInputLinear31 ad p z N i j t a =
      ∑ n ∈ Finset.range N, t ^ n • DiagonalBar.Prism.ev (z.co n) j [(a, i)] := by
  simp only [originalPrismSingletonWeightedInputLinear31, LinearMap.sum_apply,
    LinearMap.smul_apply, originalPrismSingletonInputLinear_apply31]

#print axioms originalPrismSingletonInputLinear_apply31
#print axioms originalPrismSingletonWeightedInputLinear_apply31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
