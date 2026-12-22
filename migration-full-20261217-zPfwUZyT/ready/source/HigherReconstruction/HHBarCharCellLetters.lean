import HigherReconstruction.HHBarCharCellFamily

/-! Closed polynomial twists and literal square-zero partners. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

open Polys
namespace Family
variable [CharZero k] (M : Omission T b) (h : S ⊆ T)
  {u v : End k I} (f : _root_.Polynomial k)
set_option maxHeartbeats 650000


omit [CharZero k] in
theorem by_even (hu : u ∈ central k T) (gv : wt 0 v) (hv : v ∈ central k T) :
    sectionP f u * sectionP 1 v = sectionP 1 v * sectionP f u := by
  funext t
  have e := section_super hu (section_good hv gv)
  rw [if_pos (show (0:ℤ)%2=0 by decide)] at e
  rw [Pi.mul_apply,Pi.mul_apply,sectionP_one,sectionP,smul_mul_assoc,mul_smul_comm,e]

omit [CharZero k] in
theorem by_odd (hu : u ∈ central k T) (gu : wt 1 u) (hv : v ∈ central k T) (gv : wt 1 v) :
    sectionP f u * sectionP f v = -(sectionP f v * sectionP f u) := by
  funext t
  have e := section_sign hu gu (section_good hv gv)
  have hs (x : ordinary k I) : (-1:k) • x = -x := neg_one_smul k x
  rw [koszulSign,if_neg (by decide),hs] at e
  rw [Pi.mul_apply,Pi.neg_apply,Pi.mul_apply,sectionP,sectionP,
    smul_mul_assoc,mul_smul_comm,e,smul_neg,smul_neg]
  rw [smul_mul_assoc,mul_smul_comm]

theorem self_annihilation (hu : u ∈ central k T) (gu : wt 1 u) :
    sectionP f u * sectionP f u = 0 := by
  have e := by_odd f hu gu hu gu
  apply (show IsUnit (2:k) from isUnit_iff_ne_zero.mpr (by exact two_ne_zero)).smul_eq_zero.mp
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp e

def twist (hu : u ∈ central k T) (gu : wt 1 u) : HigherReconstruction.Characteristic.Envelope.Twist (base M h) where
  w := sectionP f u
  grade := grade M h f hu gu
  mc := by rw [closed M h f hu,self_annihilation f hu gu,zero_add]

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem even_word_zero (i : T) (w : List T) (q : ℤ) (c : k) :
    part (i::w) q c * part (i::w) q c = 0 := by
  rw [part,smul_mul_assoc,mul_smul_comm,←Point.mono_append]
  have a : ¬ ((i::w)++(i::w)).Nodup := by simp
  rw [Point.not_nodup _ a,smul_zero,smul_zero]

omit [CharZero k] [DecidableEq I] in
theorem zero_even (hv : v*v=0) : sectionP 1 v * sectionP 1 v = 0 := by
  funext t
  rw [Pi.mul_apply,sectionP_one,←map_mul,hv,map_zero]
  rfl

#print axioms twist
#print axioms self_annihilation
#print axioms even_word_zero
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
