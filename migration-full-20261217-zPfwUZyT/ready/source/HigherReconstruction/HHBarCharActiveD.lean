import HigherReconstruction.HHBarCharBody

/-!
The differential on the active factor is the actual matrix obtained
by deleting the omitted-coordinate summands from D. It has the same
curvature, is constant in every omitted variable, and anticommutes
with both members of every omitted CAR pair.
-/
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


def tailD (k : Type*) [Field k] (T : Finset I) : ordinary k I :=
  ∑ i ∈ T, coord k i • c (P k I) i

def baseD (T : Finset I) (b : I → P k I) := D b - tailD k T

omit [Fintype I] in
theorem tail_insert (hi : i ∉ T) :
    tailD k (insert i T) = coord k i • c (P k I) i + tailD k T := by
  rw [tailD,Finset.sum_insert hi,tailD]

omit [DecidableEq I] in
theorem tail_grade (k : Type*) [Field k] (T : Finset I) : wt 1 (tailD k T) := by
  apply (rows k I 1).sum_mem
  intro j _
  exact degree.scalar (Mono.single _ _ (show (2:ℤ)*0=0 by decide)) (c_wt (A:=P k I) j)

omit [DecidableEq I] in
theorem base_grade (T : Finset I) (b : I → P k I) : wt 1 (baseD T b) :=
  (D_degree b).sub (tail_grade k T)

omit [DecidableEq I] in
theorem tail_odd (k : Type*) [Field k] (T : Finset I) : parity (tailD k T) = -tailD k T := by
  rw [parity_twist 1 _ (tail_grade k T),twist,if_neg (by decide)]

omit [DecidableEq I] in
theorem base_odd (T : Finset I) (b : I → P k I) : parity (baseD T b) = -baseD T b := by
  rw [parity_twist 1 _ (base_grade T b),twist,if_neg (by decide)]

omit [Fintype I] [DecidableEq I] in
theorem tail_E (k : Type*) [Field k] (T : Finset I) :
    tailD k T ∈ Point.E (omitted k (slot T)) 1 := by
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (Point.mono_single (omitted k (slot T)) (⟨j,hj⟩ : T))

theorem base_sq [CharZero k] (ad : Adapted T b) :
    baseD T b * baseD T b = D b * D b := by
  have hd : delta (D b) (tailD k T) = 0 :=
    Point.omitted (omitted k (slot T)) (omitted_column (slot T) (fun j => ad.1 _ j.property))
      (tail_E k T)
  have e := Point.odd_square (omitted k (slot T)) two (tail_E k T) (tail_odd k T)
  rw [delta_apply,tail_odd,Point.negmul,sub_neg_eq_add] at hd
  rw [baseD,sub_mul,mul_sub,mul_sub,e,sub_zero,← sub_add_eq_sub_sub,hd,sub_zero]

theorem wipe_tail (hi : i ∈ T) : wipe k i (tailD k T) = tailD k T - coord k i • c (P k I) i := by
  have e : wipe k i (tailD k (T.erase i)) = tailD k (T.erase i) := by
    rw [tailD,map_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [wipe,change_smul,eraseL_coord,if_neg (Finset.mem_erase.mp hj).1]
    exact congrArg (coord k j • ·) (change_take (eraseL k i) j)
  have eq := tail_insert (k:=k) (Finset.notMem_erase i T)
  rw [Finset.insert_erase hi] at eq
  rw [eq,map_add,e,add_sub_cancel_left,wipe,change_smul,eraseL_coord,if_pos rfl,zero_smul,zero_add]

theorem wipe_base [CharZero k] (ad : Adapted T b) (hi : i ∈ T) :
    wipe k i (baseD T b) = baseD T b := by
  rw [baseD,map_sub,wipe_D ad hi,wipe_tail hi]
  abel

theorem cut_base (ad : Adapted T b) (hi : i ∈ T) : cut k i (baseD T b) = 0 := by
  have h : delta (D b) (c (P k I) i) = 0 :=
    omitted_closed (slot T) (fun j => ad.1 _ j.property) (⟨i,hi⟩ : T)
  have e : cut k i (D b) = 0 :=
    Car.lower_closed (D_odd b) (parity_contract (LinearMap.proj i : Module.Dual (Target k I) (I → Target k I))) h
  have f : cut k i (tailD k T) = 0 :=
    Point.contract_closed (omitted k (slot T)) (⟨i,hi⟩ : T) (tail_E k T)
  rw [baseD,map_sub,e,f,sub_zero]

theorem lower_base (b : I → P k I) (hi : i ∈ T) : lower k i (baseD T b) = 0 := by
  have a : lower k i (D b) = CompletedDiagonalOperators.scalar (coord k i) := by
    rw [lower,delta_apply,D_odd,Point.negmul,sub_neg_eq_add,add_comm]
    have h := delta_wedge (row k I) (column b) (e (P k I) i)
    rw [← D_eq,delta_apply,parity_wedge,Point.negmul,sub_neg_eq_add,row_axis] at h
    exact h
  have t : lower k i (tailD k T) = CompletedDiagonalOperators.scalar (coord k i) := by
    rw [tailD,map_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [map_smul,lower,rise,c,delta_apply,parity_contract,Point.negmul,sub_neg_eq_add,
        add_comm,basicCAR,LinearMap.proj_apply,e,Pi.single_eq_same,CompletedDiagonalOperators.scalar,
        map_one,CompletedDiagonalOperators.scalar,Algebra.algebraMap_eq_smul_one]
    · intro j _ hj
      rw [map_smul,lower,rise,c,delta_apply,parity_contract,Point.negmul,sub_neg_eq_add,
        add_comm,basicCAR,LinearMap.proj_apply,e,Pi.single_eq_of_ne hj,
        CompletedDiagonalOperators.scalar,map_zero,smul_zero]
  rw [baseD,map_sub,a,t,sub_self]

theorem base_agree (b : I → P k I) (hx : x ∈ good k T n) :
    delta (baseD T b) x = delta (D b) x := by
  have e : tailD k T*x = parity x*tailD k T := by
    rw [tailD,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := (hx.2 i hi).1
    rw [cut,delta_apply,sub_eq_zero] at h
    rw [smul_mul_assoc,mul_smul_comm,h]
  rw [baseD,delta_apply,sub_mul,mul_sub,e,delta_apply]
  abel

#print axioms base_sq
#print axioms base_agree
#print axioms lower_base
#print axioms wipe_base
end Axis
end HigherReconstruction.Characteristic.K
