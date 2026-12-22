import HigherReconstruction.DiagonalJetEuler

/-!
# Solving the exterior gradient problem in each successive quotient
The numerator is defined using the entire inhomogeneous vector, without
choosing any splitting of the powers of the radical.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T

def numerator (v : T → End k I) := ∑ i : T, gen k i * v i

omit [Fintype I] in
theorem del_prod (i j : T) (u : End k I) :
    del k j (gen k i * u) = (if i=j then u else 0) - gen k i * del k j u := by
  have e := Point.partial_single em (basisVec k j) i
  unfold del gen Point.partialOp at *
  rw [delta_mul,e,parity_contract,Point.negmul,← sub_eq_add_neg,scalar,
    eval_basis]
  split
  · rw [map_one,one_mul]
  · rw [map_zero,zero_mul]

omit [Fintype I] in
theorem del_numerator (v : T → End k I) (j : T) :
    del k j (numerator v) = v j - ∑ i : T, gen k i * del k j (v i) := by
  simp only [numerator,map_sum,del_prod,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

omit [Fintype I] [DecidableEq I] in
theorem numerator_mem {v : T → End k I} (h : ∀ i, v i ∈ Ef m) :
    numerator v ∈ Ef (m+1) := by
  rw [numerator,Nat.add_comm m]
  exact Submodule.sum_mem _ fun i _ => Point.product em (Point.mono_single em i) (h i)

theorem numerator_weight {v : T → End k I} (h : ∀ i, wt 0 (v i)) :
    wt 1 (numerator v) := by
  unfold numerator
  generalize (Finset.univ : Finset T) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact degree.zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact degree.add (degree.mul (contraction_wt i) (h i)) ih

omit [Fintype I] in
theorem integral_mod {v : T → End k I} (h : ∀ i, v i ∈ Ef m)
    (compat : ∀ i j, del k j (v i) + del k i (v j) ∈ Ef m) (j : T) :
    del k j (numerator v) - (m+1) • v j ∈ Ef (m+1) := by
  have r := numerator_mem (v:=fun i => del k j (v i) + del k i (v j)) (fun i => compat i j)
  simp only [numerator,mul_add,Finset.sum_add_distrib] at r
  have t := euler_mod (h j)
  rw [eu_apply] at t
  have a := Submodule.sub_mem _ t r
  rw [del_numerator,succ_nsmul]
  convert a using 1
  abel

omit [Fintype I] in
theorem direction_zero (u : End k I) : direction (0:T→k) u = 0 := by
  simp only [direction_apply,Pi.zero_apply,atom_zero,zero_smul,Finset.sum_const_zero]

omit [Fintype I] in
theorem direction_unit (a : T → k) (i : T) (h : ∀ j, a j = if j=i then 1 else 0)
    (u : End k I) : direction a u = del k i u := by
  rw [direction_apply,Finset.sum_eq_single i]
  · rw [h,if_pos rfl,atom_one,one_smul]
  · intro j _ hj
    rw [h,if_neg hj,atom_zero,zero_smul]
  · simp

#print axioms del_prod
#print axioms del_numerator
#print axioms numerator_weight
#print axioms integral_mod
#print axioms direction_unit
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
