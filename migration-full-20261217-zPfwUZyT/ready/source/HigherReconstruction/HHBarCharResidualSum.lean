import HigherReconstruction.HHBarCharResidualExpand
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

def residualB (S : Finset I) (b : I → P k I) (i : Rest S) : P k (Rest S) :=
  shrinkP k S (b i.1)

theorem sum_rest {A : Type*} [AddCommMonoid A] (S : Finset I)
    (f : I → A) (h : ∀ i ∈ S, f i = 0) :
    (∑ i, f i) = ∑ i : Rest S, f i.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∉ S) f]
  have e : (∑ i : {i : I // ¬ i ∉ S}, f i.1) = 0 :=
    Finset.sum_eq_zero fun i _ => h _ (not_not.mp i.property)
  rw [e,add_zero]

theorem residual_split (S : Finset I) (hb : Splits F b) :
    Splits (shrinkP k S F) (residualB S b) := by
  have e := congrArg (shrinkP k S) hb
  rw [map_sum] at e
  unfold Splits
  rw [← e,sum_rest S (fun i => shrinkP k S (X i * b i))]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul,shrinkP,substAlgHom_X,variablesOut,dif_pos i.property]
    rfl
  · intro i hi
    rw [map_mul,shrinkP,substAlgHom_X,variablesOut,dif_neg (not_not.mpr hi),zero_mul]

theorem row_restrict (S : Finset I) :
    (row k I).comp (extendV (Target k I) S) =
      rowAll (fun i : Rest S => coord k i.1) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,row,rowAll_apply,rowAll_apply,sum_rest S
    (fun i => coord k i * extendV (Target k I) S v i)]
  · refine Finset.sum_congr rfl ?_
    intro i _
    exact congrArg (coord k i.1 * ·) (congrFun (restrict_extend v) i)
  · intro i hi
    have e : extendV (Target k I) S v i = 0 := dif_neg (not_not.mpr hi)
    rw [e,mul_zero]

theorem column_restrict (S : Finset I) (b : I → P k I) :
    restrictV (Target k I) S (column (adapt S b)) =
      (fun i : Rest S => inlineL k S (column (residualB S b) i)) := by
  funext i
  change AddMonoidAlgebra.single 1 (adapt S b i.1) =
    inlineL k S (AddMonoidAlgebra.single 1 (residualB S b i))
  rw [adapt,if_neg i.property,inlineL,laurent_single,residualB]
  exact congrArg (AddMonoidAlgebra.single (1:ℤ)) (inline_shrink (S:=S) _).symm

theorem row_inline (i : Rest S) :
    inlineL k S (coord k i) = coord k i.1 := by
  rw [coord,coord,inlineL,laurent_single]
  exact congrArg (AddMonoidAlgebra.single (0:ℤ)) (substAlgHom_X (R:=k) (safeIn k S) i)

#print axioms residual_split
#print axioms row_restrict
#print axioms column_restrict
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
