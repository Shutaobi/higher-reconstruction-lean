import D5ActualCentralMcKayD5SpinTwoGeneratedModule
import D5ActualCentralMcKayD5OriginalUpperRead
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! The non-spin rank-one candidate on the literal original
central surface. Multiplication by ab takes its two upper reads
r,d/2 to the original ideal (u,X), as an actual R-linear map,
once faithfulness of the invariant reader is supplied. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X coeff)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]
local notation "Q" => OriginalD5DuValRing K
local notation "B" => D5McKayUpperRing K
local notation "r" => ((X false : D5McKayUpperRing K) * X true)
local notation "d" => (C (1 / 2 : K) * ((X false : D5McKayUpperRing K) ^ 6 - X true ^ 6))
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)

def originalD5LongRankOneIdeal : Ideal Q :=
  Ideal.span ({q (X Chart.Axis.u), q (X Chart.Axis.x)} : Set Q)

private theorem originalD5UpperAxis_nonzero (a : Bool) : (X a : B) ≠ 0 := by
  intro h
  have h' := congrArg (fun v : B => coeff (Finsupp.single a 1) v) h
  rw [MvPowerSeries.coeff_X, if_pos rfl, map_zero] at h'
  exact one_ne_zero h'

theorem originalD5McKayUpper_r_cancel : Function.Injective (fun v : B => r * v) := by
  have hr : r ≠ (0 : B) := mul_ne_zero (originalD5UpperAxis_nonzero K false) (originalD5UpperAxis_nonzero K true)
  intro x y h
  have hz : r * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hr)

variable [CharZero K] (i : K) (hi : i ^ 2 = -1)
local notation "f" => originalD5DuValMcKayRead K i hi

def originalD5LongRankOneUpper :
    letI : Algebra Q B := f.toAlgebra
    Submodule Q B :=
  letI : Algebra Q B := f.toAlgebra
  Submodule.span Q ({r, d} : Set B)

def originalD5LongRankOneModule_equiv (inj : Function.Injective f) :
    letI : Algebra Q B := f.toAlgebra
    originalD5LongRankOneUpper K i hi ≃ₗ[Q] originalD5LongRankOneIdeal K := by
  letI : Algebra Q B := f.toAlgebra
  refine spinTwoGeneratedLinearEquiv (R := Q) (S := B) r r d
    (q (X Chart.Axis.u)) (q (X Chart.Axis.x)) inj (originalD5McKayUpper_r_cancel K) ?_ ?_
  · change f (q (X Chart.Axis.u)) = _
    rw [originalD5DuValMcKayRead_X K i hi Chart.Axis.u]
    exact pow_two r
  · change f (q (X Chart.Axis.x)) = _
    rw [originalD5DuValMcKayRead_X K i hi Chart.Axis.x]
    change invariantX (X false : B) (X true) (C (1 / 2 : K)) = _
    unfold invariantX
    ring

theorem originalD5LongRankOneModule_equiv_read (inj : Function.Injective f)
    (v : originalD5LongRankOneUpper K i hi) :
    f ((originalD5LongRankOneModule_equiv K i hi inj v) : Q) = r * (v : B) := by
  letI : Algebra Q B := f.toAlgebra
  unfold originalD5LongRankOneModule_equiv
  apply spinTwoGeneratedLinearEquiv_reads

#print axioms originalD5McKayUpper_r_cancel
#print axioms originalD5LongRankOneModule_equiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
