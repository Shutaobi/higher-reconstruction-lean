import HigherReconstruction.HHBarCharResidualSmall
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

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}
namespace Small

def variablesOut (k : Type*) [Field k] (S : Finset I) (i : I) : P k (Rest S) :=
  if hi : i ∉ S then X (⟨i,hi⟩ : Rest S) else 0

def variablesIn (k : Type*) [Field k] (S : Finset I) (i : Rest S) : P k I := X i.1

theorem safeOut (k : Type*) [Field k] (S : Finset I) : HasSubst (variablesOut k S) :=
  hasSubst_of_constantCoeff_zero (fun _ => by unfold variablesOut;split <;> simp)

theorem safeIn (k : Type*) [Field k] (S : Finset I) : HasSubst (variablesIn k S) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

def shrinkP (k : Type*) [Field k] (S : Finset I) : P k I →ₐ[k] P k (Rest S) :=
  substAlgHom (safeOut k S)

def inlineP (k : Type*) [Field k] (S : Finset I) : P k (Rest S) →ₐ[k] P k I :=
  substAlgHom (safeIn k S)

theorem shrink_inline (f : P k (Rest S)) : shrinkP k S (inlineP k S f) = f := by
  rw [shrinkP,inlineP,substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (safeIn k S) (safeOut k S)]
  have e : (fun i => MvPowerSeries.subst (variablesOut k S) (variablesIn k S i)) = X := by
    funext i
    rw [variablesIn,subst_X (safeOut k S),variablesOut,dif_pos i.property]
  rw [e,subst_self];rfl

theorem inline_shrink (f : P k I) : inlineP k S (shrinkP k S f) =
    FormalCoordinateErasure.erase S f := by
  rw [shrinkP,inlineP,substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (safeOut k S) (safeIn k S),FormalCoordinateErasure.erase,rescale_eq_subst]
  have e : (fun i => MvPowerSeries.subst (variablesIn k S) (variablesOut k S i)) =
      FormalCoordinateErasure.mask (R:=k) S • (X : I → P k I) := by
    funext i
    change _ = FormalCoordinateErasure.mask (R:=k) S i • (X i : P k I)
    rw [variablesOut,FormalCoordinateErasure.mask]
    by_cases h : i ∈ S
    · rw [dif_neg (not_not.mpr h),if_pos h,zero_smul,← substAlgHom_apply (safeIn k S),map_zero]
    · rw [dif_pos h,if_neg h,one_smul,subst_X (safeIn k S)];rfl
  rw [e]

theorem erase_sub (f : P k I) (h : T ⊆ S) :
    FormalCoordinateErasure.erase T (FormalCoordinateErasure.erase S f) =
      FormalCoordinateErasure.erase S f := by
  have e : FormalCoordinateErasure.mask (R:=k) S * FormalCoordinateErasure.mask T =
      FormalCoordinateErasure.mask S := by
    funext i
    by_cases hi : i ∈ T
    · simp [FormalCoordinateErasure.mask,hi,h hi]
    · simp [FormalCoordinateErasure.mask,hi]
  rw [FormalCoordinateErasure.erase,FormalCoordinateErasure.erase,rescale_rescale,e]

theorem erase_inline (hi : i ∈ S) (f : P k (Rest S)) :
    FormalCoordinateErasure.erase {i} (inlineP k S f) = inlineP k S f := by
  have e : FormalCoordinateErasure.erase S (inlineP k S f) = inlineP k S f := by
    rw [← inline_shrink,shrink_inline]
  exact (congrArg (FormalCoordinateErasure.erase {i}) e).symm.trans
    ((erase_sub _ (Finset.singleton_subset_iff.mpr hi)).trans e)

theorem erase_whole (f : P k I) (h : ∀ i ∈ S, FormalCoordinateErasure.erase {i} f=f) :
    FormalCoordinateErasure.erase S f = f := by
  induction S using Finset.induction_on with
  | empty =>
    simp [FormalCoordinateErasure.erase,
      show FormalCoordinateErasure.mask (R:=k) (∅ : Finset I) = 1 from
        funext (fun _ => by simp [FormalCoordinateErasure.mask]),rescale_one]
  | @insert i S hi ih =>
    rw [erase_insert,h i (Finset.mem_insert_self _ _)]
    exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

#print axioms inline_shrink
#print axioms shrink_inline
#print axioms erase_inline
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
