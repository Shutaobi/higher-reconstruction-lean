import HigherReconstruction.HHBarCharWipe
import HigherReconstruction.HHBarCharCAR
import HigherReconstruction.HHBarCharAxisTest
import HigherReconstruction.HHBarCharTwoObjects
import HigherReconstruction.DiagonalSupertrace

/-! Compute the erased differential, not just the associated graded.
For a homogeneous matrix independent of sᵢ the defect is exactly
sᵢ times supercommutation with its omitted contraction. -/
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


abbrev cut (k : Type*) [Field k] (i : I) := delta (c (P k I) i)
abbrev rise (k : Type*) [Field k] (i : I) := wedge (R:=Target k I) (e (P k I) i)

theorem wipe_rise (i j : I) : wipe k i (rise k j) = rise k j := by
  rw [wipe,rise,change_wedge]
  congr 1
  funext a
  by_cases h : a = j
  · subst a; simp [e]
  · simp [e,h]

theorem wipe_cut (i j : I) (f : ordinary k I) :
    wipe k i (cut k j f) = cut k j (wipe k i f) := by
  have he : changeRing I (eraseL k i) (c (P k I) j) = c (P k I) j := change_take _ _
  rw [wipe,cut,delta_apply,map_sub,map_mul,map_mul,change_parity,he,delta_apply]

theorem wipe_row (i : I) :
    rowAll (fun j => eraseL k i (coord k j)) = row k I - coord k i • LinearMap.proj i := by
  apply (Pi.basisFun (Target k I) I).ext
  intro j
  rw [Pi.basisFun_apply,rowAll_basis,row,LinearMap.sub_apply,rowAll_basis,
    LinearMap.smul_apply,LinearMap.proj_apply,eraseL_coord]
  by_cases h : j = i
  · subst j; simp
  · rw [if_neg h,Pi.single_eq_of_ne (Ne.symm h),smul_zero,sub_zero]

theorem wipe_D [CharZero k] (ad : Adapted T b) {i : I} (hi : i ∈ T) :
    wipe k i (D b) = D b - coord k i • c (P k I) i := by
  have hc : (fun j => eraseL k i (column b j)) = column b := by
    funext j
    rw [column,eraseL_single,Flow.derivative_zero i (ad.2 i hi j)]
  rw [wipe,D_eq,row,change_factorization,hc,wipe_row,factorization,map_sub,map_smul,
    factorization,row,c]
  abel

theorem wipe_mixed {p q : ordinary k I} {i : I}
    (hp : wipe k i p = p - coord k i • c (P k I) i)
    (hq : wipe k i q = q - coord k i • c (P k I) i) (z : ordinary k I) :
    wipe k i (mixed p q z) = mixed p q (wipe k i z) - coord k i • cut k i (wipe k i z) := by
  have he : wipe k i (parity z) = parity (wipe k i z) := change_parity _ _
  rw [mixed_apply,map_sub,map_mul,map_mul,hp,hq,he,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,mixed_apply,cut,delta_apply,smul_sub]
  abel

omit [Fintype I] in
theorem cut_rise (i j : I) (x : ordinary k I) :
    cut k i (rise k j * x) = (if i=j then x else 0) - rise k j * cut k i x := by
  rw [cut,rise,c,ca,LinearMap.proj_apply,e]
  by_cases h : i = j
  · subst j; simp
  · rw [Pi.single_eq_of_ne h,zero_smul,if_neg h]

omit [Fintype I] [DecidableEq I] in
theorem cut_cut (i j : I) (x : ordinary k I) :
    cut k i (cut k j x) = -cut k j (cut k i x) := contractions _ _ _

omit [DecidableEq I] in
theorem cut_wt {x : ordinary k I} (h : wt n x) (i : I) : wt (n+1) (cut k i x) :=
  mixed_wt _ _ (c_wt i) (c_wt i) n x h

theorem rise_wt {x : ordinary k I} (h : wt n x) (i : I) : wt (n-1) (rise k i * x) := by
  rw [show n-1 = -1+n by omega]
  exact degree.mul (axis_grade i) h

#print axioms wipe_D
#print axioms wipe_mixed
#print axioms cut_rise
#print axioms cut_wt
end Axis
end HigherReconstruction.Characteristic.K
