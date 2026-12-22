import HigherReconstruction.HHBarCharResidualSmall
import HigherReconstruction.HHBarCharAxes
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
open HigherReconstruction.Characteristic.Residual
variable {R : Type*} [CommRing R]

theorem restrict_axis (S : Finset I) (i : I) :
    extendV R S (restrictV R S (Pi.single i 1)) =
      if i ∈ S then 0 else Pi.single i 1 := by
  split
  · rename_i hi;rw [pull_zero hi,map_zero]
  · rename_i hi
    funext j
    rw [extend_restrict]
    split
    · rename_i hj
      rw [Pi.single_eq_of_ne (fun h : j=i => hi (h ▸ hj))]
    · rfl

theorem project_graded (S : Finset I) (z : Λ R I) :
    expandE R S (compressE R S z) = HigherReconstruction.Characteristic.Residual.project R S.toList z := by
  refine HigherReconstruction.Characteristic.Residual.axes
    (fun x => expandE R S (compressE R S x) = HigherReconstruction.Characteristic.Residual.project R S.toList x) ?_ ?_ ?_ ?_ z
  · dsimp only;rw [map_one,map_one,HigherReconstruction.Characteristic.Residual.project_one]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy]
  · intro a x hx
    rw [map_smul,map_smul,map_smul,hx]
  · intro i x hx
    rw [HigherReconstruction.Characteristic.Residual.project_put]
    simp only [Finset.mem_toList]
    rw [HigherReconstruction.Characteristic.Residual.put,wedge_apply,map_mul,map_mul,hx,
      show expandE R S (compressE R S (ExteriorAlgebra.ι R (Pi.single i 1))) =
        ExteriorAlgebra.ι R (extendV R S (restrictV R S (Pi.single i 1))) by
          rw [expandE,compressE,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι],
      restrict_axis]
    split
    · rw [map_zero,zero_mul]
    · rfl

theorem right_project (f : DiagonalOrdinary.E R I) (l : List I)
    (h : ∀ j ∈ l, f * HigherReconstruction.Characteristic.Residual.put R j = 0) (z : Λ R I) : f (HigherReconstruction.Characteristic.Residual.project R l z) = f z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [HigherReconstruction.Characteristic.Residual.project,Module.End.mul_apply,HigherReconstruction.Characteristic.Residual.block_apply,map_sub,← Module.End.mul_apply f (HigherReconstruction.Characteristic.Residual.put R i),
      h i List.mem_cons_self,LinearMap.zero_apply,sub_zero]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem vacant_l (h : Vacant S x) (z : Λ (Target k I) I) :
    expandE (Target k I) S (compressE (Target k I) S (x z)) = x z := by
  rw [project_graded]
  refine HigherReconstruction.Characteristic.Residual.project_fixed _ _ (fun j hj => ?_)
  exact DFunLike.congr_fun (h j (Finset.mem_toList.mp hj)).1 z

theorem vacant_r (h : Vacant S x) (z : Λ (Target k I) I) :
    x (expandE (Target k I) S (compressE (Target k I) S z)) = x z := by
  rw [project_graded]
  exact right_project _ _ (fun j hj => (h j (Finset.mem_toList.mp hj)).2) _

#print axioms project_graded
#print axioms vacant_l
#print axioms vacant_r
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
