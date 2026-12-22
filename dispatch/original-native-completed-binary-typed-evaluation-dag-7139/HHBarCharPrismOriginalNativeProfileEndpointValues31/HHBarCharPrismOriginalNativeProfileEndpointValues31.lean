import HigherReconstruction.HHBarCharPrismOriginalNativeProfileValues31
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Linearity of the two ordered matrix endpoint products applied to
one actual native singleton profile evaluation. No pairing of two
independently varying factors is interchanged with a sum. -/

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

theorem originalPrismNativeSingletonValueAt_leftMulRange31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (a : (M.reduced (time i t) (time j t)).X q)
    (v : ordinary k I) (N : ℕ)
    (hN : (originalPrismNativeSingletonProfile31 M ad p q z i j t a).bound ≤ N) :
    v * (originalPrismNativeSingletonValueAt31 M ad p q z i j t a).val =
      ∑ r ∈ Finset.range N, t ^ r • (v * (originalPrismSingletonNativeCoeff31 M ad p q z r i j t a).val) := by
  rw [originalPrismNativeSingletonValueAt_valRange31 M ad p q z i j t a N hN, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ =>
    mul_smul_comm (t ^ r) v (originalPrismSingletonNativeCoeff31 M ad p q z r i j t a).val)

theorem originalPrismNativeSingletonValueAt_rightMulRange31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (a : (M.reduced (time i t) (time j t)).X q)
    (β : k) (v : ordinary k I) (N : ℕ)
    (hN : (originalPrismNativeSingletonProfile31 M ad p q z i j t a).bound ≤ N) :
    (β • (originalPrismNativeSingletonValueAt31 M ad p q z i j t a).val) * v =
      ∑ r ∈ Finset.range N, t ^ r •
        ((β • (originalPrismSingletonNativeCoeff31 M ad p q z r i j t a).val) * v) := by
  rw [originalPrismNativeSingletonValueAt_valRange31 M ad p q z i j t a N hN,
      Finset.smul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  let y : ordinary k I := (originalPrismSingletonNativeCoeff31 M ad p q z r i j t a).val
  change (β • (t ^ r • y)) * v = t ^ r • ((β • y) * v)
  rw [smul_comm β (t ^ r) y, smul_mul_assoc]

#print axioms originalPrismNativeSingletonValueAt_leftMulRange31
#print axioms originalPrismNativeSingletonValueAt_rightMulRange31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
