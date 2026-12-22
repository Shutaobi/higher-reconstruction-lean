import HigherReconstruction.DiagonalJetNil

/-!
# The odd directional derivative as a sum of actual signed contractions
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
abbrev gen (k : Type*) [Field k] (i : T) : End k I := contract (omitted0 k T i)
abbrev basisVec (k : Type*) [Field k] (i : T) : I → Periodic k := Pi.single i.val 1
abbrev del (k : Type*) [Field k] (i : T) := Point.partialOp (R:=Periodic k) (basisVec k i)
variable (a : T → k)

def direction (a : T → k) : End k I →ₗ[Periodic k] End k I :=
  ∑ j : T, atom (a j) • del k j

omit [Fintype I] in
theorem direction_apply (u : End k I) :
    direction a u = ∑ j : T, atom (a j) • del k j u := by
  rw [direction,LinearMap.sum_apply]
  rfl

omit [Fintype I] in
theorem eval_basis (i j : T) : em i (basisVec k j) = if i=j then 1 else 0 := by
  change (Pi.single j.val 1 : I → Periodic k) i.val = _
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,Pi.single_eq_same]
  · rw [if_neg h,Pi.single_eq_of_ne (fun e => h (Subtype.ext e))]

omit [Fintype I] in
theorem direction_head (i : T) (u : End k I) :
    ∑ j : T, atom (a j) • (em i (basisVec k j) • u) = atom (a i) • u := by
  rw [Finset.sum_eq_single i]
  · rw [eval_basis,if_pos rfl,one_smul]
  · intro j _ h
    rw [eval_basis,if_neg (Ne.symm h),zero_smul,smul_zero]
  · simp

omit [Fintype I] in
theorem direction_cons (i : T) (w : List T) :
    direction a (Point.mono em (i::w)) =
      atom (a i) • Point.mono em w - gen k i * direction a (Point.mono em w) := by
  rw [direction_apply,direction_apply,Finset.mul_sum,← direction_head a i (Point.mono em w),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [del,Point.partial_cons,smul_sub,mul_smul_comm]

omit [Fintype I] in
theorem part_rule (i : T) (w : List T) (q : ℤ) (r : k) :
    direction a (part (i::w) q r) =
      atom (a i) • part w q r - gen k i * direction a (part w q r) := by
  rw [part,part,map_smul,map_smul,direction_cons,smul_sub,smul_comm,mul_smul_comm]

omit [Fintype I] in
theorem del_mem (i : T) (h : u ∈ Ef (m+1)) : del k i u ∈ Ef m :=
  Point.partial_mem em (basisVec k i) h

omit [Fintype I] in
theorem direction_mem (h : u ∈ Ef (m+1)) : direction a u ∈ Ef m := by
  rw [direction_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (del_mem j h)

#print axioms direction_cons
#print axioms part_rule
#print axioms direction_mem
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
