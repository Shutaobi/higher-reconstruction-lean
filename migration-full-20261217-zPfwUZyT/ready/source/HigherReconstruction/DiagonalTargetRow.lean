import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.DiagonalExteriorPeak

/-!
# Vacuum row lifts and rank-one matrix decomposition at the origin
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

open FormalDiagonalSubstitution CompletedDiagonalOperators CompletedDiagonalSpecialization
  CompletedDiagonalFormal DiagonalOrdinary DiagonalMixed DiagonalExterior ExteriorFiniteBasis
  DiagonalResidue DiagonalEnd
variable [Fintype I] {F : P k I} {b : I → P k I} (hb : Splits F b)

def matrixUnit (U V : Probe (R k I) p) (i : U.frame.idx) (j : V.frame.idx)
    {n : ℤ} (e : U.frame.w i - V.frame.w j = n) : (Maps U V).X n :=
  ⟨(U.frame.b.coord i).smulRight (V.frame.b j),by
    intro m x hx
    rw [U.frame.grade] at hx
    rw [V.frame.grade]
    intro a
    rw [LinearMap.smulRight_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self]
    by_cases h : j = a
    · subst a
      rw [Finsupp.single_eq_same,mul_one,show m+n+V.frame.w j=m+U.frame.w i by omega]
      exact hx i
    · rw [Finsupp.single_eq_of_ne (Ne.symm h),mul_zero]
      exact Mono.zero _⟩

variable (T : Probe (R k I) (curvature F))

def insertRow (i : T.frame.idx) : (Maps T (point hb)).X (T.frame.w i) :=
  matrixUnit T (point hb) i (vacuum (Fintype.card I)) (by
    change T.frame.w i - weight _ (vacuum _) = _
    rw [vacuum_weight,sub_zero])

def readRow (i : T.frame.idx) : (Maps (point hb) T).X (-T.frame.w i) :=
  matrixUnit (point hb) T (vacuum (Fintype.card I)) i (by
    change weight _ (vacuum _) - T.frame.w i = _
    rw [vacuum_weight,zero_sub])

theorem rank_one (i : T.frame.idx) (x : T.space) :
    (readRow hb T i).val ((insertRow hb T i).val x) = T.frame.b.repr x i • T.frame.b i := by
  unfold readRow insertRow matrixUnit
  simp only [LinearMap.smulRight_apply,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_eq_same,one_smul]

theorem rows_id :
    (∑ i, product (neg_add_cancel (T.frame.w i)) (insertRow hb T i) (readRow hb T i)) =
      idMap T := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [Submodule.coe_sum,LinearMap.sum_apply]
  simp only [product_val,rank_one]
  exact T.frame.b.sum_repr x

#print axioms matrixUnit
#print axioms rows_id
end HigherReconstruction.PointRecovery
end
