import HigherReconstruction.HHBarCharResidualSum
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
variable (S : Finset I) (b : I → P k I)

theorem tail_push (z : Λ (Target k I) (Rest S)) :
    tailD k S (expandE (Target k I) S z) = 0 := by
  rw [tailD,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [LinearMap.smul_apply,c,push_on _ hi,smul_zero]

theorem crop_D :
    crop S (baseD S (adapt S b)) =
      changeRing (Rest S) (inlineL k S) (D (residualB S b)) := by
  have er : (fun i : Rest S => inlineL k S (coord k i)) =
      (fun i : Rest S => coord k i.1) := funext row_inline
  apply LinearMap.ext
  intro z
  rw [crop_apply,baseD,LinearMap.sub_apply,tail_push,sub_zero,D_eq,D_eq,
    show row k (Rest S) = rowAll (coord k) from rfl,
    change_factorization,er,← column_restrict]
  have ce : contract (row k I) (expandE (Target k I) S z) =
      expandE (Target k I) S (contract (rowAll (fun i : Rest S => coord k i.1)) z) := by
    rw [expandE,contract_map,row_restrict]
  rw [factorization,factorization,LinearMap.add_apply,LinearMap.add_apply,map_add,
    ce,pull_push,wedge_apply,wedge_apply,map_mul,pull_push,compressE,ExteriorAlgebra.map_apply_ι]

#print axioms crop_D
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
