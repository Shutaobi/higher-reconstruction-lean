import HigherReconstruction.DiagonalPointVacuum
import HigherReconstruction.DiagonalVectorAxes
import HigherReconstruction.DiagonalMinimalSplit

/-!
# The actual linear term of the differential at the closed point
Every derivative of an exterior basis matrix is multiplied by an entry
vanishing at the origin. This avoids any hidden constancy assumption.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open MvPowerSeries FormalSeriesPartial CompletedDiagonalSpecialization DiagonalOrdinary
open Characteristic.K.Axis.MatrixBar
variable {k : Type u} [Field k] [Fintype I] {b : I → P k I} {s : Option I} {U : Set I}

theorem lower_row {R : Type*} [CommRing R] (i : I) :
    rowAll (Pi.single i 1 : I → R) = LinearMap.proj i := by
  apply LinearMap.ext
  intro v
  rw [rowAll_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_mul,LinearMap.proj_apply]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj,zero_mul]
  · simp

theorem reduce_lower (i : I) :
    small k I (lower (P k I) i) = lower k i := by
  have d : (fun j => DiagonalOrdinary.origin k I ((Pi.single i 1 : I → Periodic (P k I)) j)) =
      Pi.single i 1 := by
    funext j
    rw [Pi.single_apply,Pi.single_apply]
    split <;> simp
  unfold lower c small
  rw [← lower_row,change_contract,d,lower_row]

theorem reduce_raise (i : I) :
    small k I (raise (P k I) i) = raise k i := by
  rw [small,raise,raise,change_wedge]
  congr 1
  funext j
  rw [e,e,Pi.single_apply,Pi.single_apply]
  split <;> simp

theorem reduced_deriv (j : I) (q : ℤ) (a : P k I) (ha : constantCoeff a = 0)
    (x : ordinary k I) :
    small k I (Vector.field j (AddMonoidAlgebra.single q a • x)) =
      AddMonoidAlgebra.single q (coeff (bump j) a) • small k I x := by
  apply coeffs_ext
  intro i l
  rw [small_entry,Vector.field_coeff,coeffs_smul,coeffs_smul,small_entry,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,origin_single,ha,AddMonoidAlgebra.single_zero,
    zero_mul,zero_add,FormalDiagonalHessian.deriv,periodicDeriv_single,origin_single,
    ← coeff_zero_eq_constantCoeff,coeff_partial]
  simp [mul_comm]

theorem expandD (b : I → P k I) :
    DiagonalOrdinary.D b =
      (∑ i, AddMonoidAlgebra.single (0 : ℤ) (MvPowerSeries.X i : P k I) • lower (P k I) i) +
      ∑ i, AddMonoidAlgebra.single (1 : ℤ) (b i) • raise (P k I) i := by
  rw [DiagonalOrdinary.D,factorization,rowAll,map_sum]
  congr 1
  · simp only [map_smul,lower,c]
  · have h := (Pi.basisFun (Target k I) I).sum_repr (fun i => AddMonoidAlgebra.single 1 (b i))
    conv_lhs => rw [← h]
    simp only [map_sum,map_smul,Pi.basisFun_apply,Pi.basisFun_repr,raise,e]

theorem reduced_D (j : I) (h : ∀ i, constantCoeff (b i) = 0) :
    small k I (Vector.field j (DiagonalOrdinary.D b)) =
      lower k j + ∑ i, AddMonoidAlgebra.single (1 : ℤ) (coeff (bump j) (b i)) • raise k i := by
  rw [expandD,map_add,map_add,map_sum,map_sum,map_sum,map_sum]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [reduced_deriv _ _ _ (constantCoeff_X _),reduce_lower,bump,coeff_index_single_self_X]
      exact one_smul (Periodic k) _
    · intro i _ hji
      rw [reduced_deriv _ _ _ (constantCoeff_X _),bump,coeff_index_single_X,
        if_neg (Ne.symm hji),AddMonoidAlgebra.single_zero,zero_smul]
    · exact fun e => (e (Finset.mem_univ _)).elim
  · apply Finset.sum_congr rfl
    intro i _
    rw [reduced_deriv _ _ _ (h i),reduce_raise]

theorem comm_D (j : I) (h : ∀ i, constantCoeff (b i) = 0)
    {x : ordinary k I} (hx : wt 0 x) (dx : delta (DiagonalOrdinary.D b) x = 0) :
    Commute (small k I (Vector.field j (DiagonalOrdinary.D b))) (small k I x) := by
  have a := congrArg (small k I) (Vector.inner j x b)
  rw [dx,map_zero,map_sub,map_zero,small_boundary h,sub_zero,parity_twist _ _ hx,
    twist,if_pos (by decide),map_sub,map_mul,map_mul] at a
  exact sub_eq_zero.mp a.symm

#print axioms reduced_deriv
#print axioms reduced_D
#print axioms comm_D
end HigherReconstruction.PointRecovery.Corner
end
