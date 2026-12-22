import HigherReconstruction.HHBarCharPrismOriginalNativeSingletonEndpointProducts31

/-! Only the two original native endpoint sums, built from the existing exact pointwise product reads. -/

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


theorem originalPrismSingletonNativeFrontWeighted_value31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    decode k T (∑ n ∈ Finset.range N,
        t ^ n • DiagonalBar.Prism.front (source ad) p (z.co n) [(MatrixBar.encode x, i)]) =
      ∑ n ∈ Finset.range N, t ^ n • ((koszulSign k ((p + 1) * q) • x.val) *
        decode k T (DiagonalBar.Prism.ev (z.co n) i [])) := by
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl (fun n _ => congrArg (fun a : ordinary k I => t ^ n • a)
    (originalPrismSingletonNative_front_product31 M ad p q z n i j t x))

theorem originalPrismSingletonNativeBackWeighted_value31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    decode k T (∑ n ∈ Finset.range N,
        t ^ n • DiagonalBar.Prism.back (source ad) (z.co n) j [(MatrixBar.encode x, i)]) =
      ∑ n ∈ Finset.range N, t ^ n • ((koszulSign k (p + 1) •
        decode k T (DiagonalBar.Prism.ev (z.co n) j [])) * x.val) := by
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl (fun n _ => congrArg (fun a : ordinary k I => t ^ n • a)
    (originalPrismSingletonNative_back_product31 M ad p q z n i j t x))

#print axioms originalPrismSingletonNativeFrontWeighted_value31
#print axioms originalPrismSingletonNativeBackWeighted_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
