import HigherReconstruction.HHBarCharPrismOriginalSingletonPrevious31
import HigherReconstruction.HHBarCharPrismOriginalNativeSingletonCoeff31

/-! Form the identical finite sum on the original native reduced field Hom terms. No raw Rees/jet evaluation or new cochain is used. -/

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


variable [CharZero k]

def originalPrismSingletonNativeWeighted31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    (M.reduced (time i t) (time j t)).X (p + q) :=
  ∑ n ∈ Finset.range N, t ^ n • originalPrismSingletonNativeCoeff31 M ad p q z n i j t x

theorem originalPrismSingletonNativeWeighted_value31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (N : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    (originalPrismSingletonNativeWeighted31 M ad p q z N i j t x).val =
      decode k T (originalPrismSingletonWeighted31 ad p z N i j t (MatrixBar.encode x)) := by
  let C := M.reduced (time i t) (time j t)
  let Y : ℕ → C.X (p + q) := fun n =>
    originalPrismSingletonNativeCoeff31 M ad p q z n i j t x
  let L₀ : C.X (p + q) →ₗ[k] ordinary k I := (space k T (p + q)).subtype
  let f (n : ℕ) : C.X (p + q) := t ^ n • Y n
  change L₀ (∑ n ∈ Finset.range N, f n) =
    decode k T (∑ n ∈ Finset.range N,
      t ^ n • DiagonalBar.Prism.ev (z.co n) j [(MatrixBar.encode x, i)])
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = t ^ n • L₀ (Y n) := L₀.map_smul (t ^ n) (Y n)
    _ = t ^ n • decode k T (DiagonalBar.Prism.ev (z.co n) j [(MatrixBar.encode x, i)]) :=
      congrArg (fun a : ordinary k I => t ^ n • a)
        (originalPrismSingletonNativeCoeff_value31 M ad p q z n i j t x)
    _ = _ := ((decode k T).map_smul (t ^ n)
      (DiagonalBar.Prism.ev (z.co n) j [(MatrixBar.encode x, i)])).symm

#print axioms originalPrismSingletonNativeWeighted31
#print axioms originalPrismSingletonNativeWeighted_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
