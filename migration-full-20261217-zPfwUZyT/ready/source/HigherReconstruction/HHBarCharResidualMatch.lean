import HigherReconstruction.HHBarCharResidualCropD
import HigherReconstruction.HHBarCharResidualAction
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
variable [CharZero k]
variable (S : Finset I) (b : I → P k I)

theorem expand_D :
    expand S (D (residualB S b)) = (C k S).P₀ * baseD S (adapt S b) := by
  have eq : crop S ((C k S).P₀ * baseD S (adapt S b)) =
      crop S (baseD S (adapt S b)) := by
    apply LinearMap.ext
    intro z
    rw [crop_apply,Module.End.mul_apply,compress_vac,crop_apply]
  rw [expand,← crop_D S b,← eq]
  exact pad_crop (core_vacant (Finset.Subset.refl S) ((C k S).active_mem (adapted S b)))

def Dₕ : (ordinaryK (residualB S b)).X 1 := ⟨D (residualB S b),D_degree (residualB S b)⟩

theorem into_D :
    (intoBody S (residualB S b) 1 (Dₕ S b)).val = baseD S (adapt S b) := by
  have h : baseD S (adapt S b) ∈ body k S S 1 := by
    rw [body_core];exact base_mem (adapted _ _)
  refine body_inj S (intoBody S (residualB S b) 1 (Dₕ S b)).property h ?_
  rw [entry]
  exact expand_D S b

theorem into_d (x : (ordinaryK (residualB S b)).X n) :
    (intoBody S (residualB S b) (n+1) ((ordinaryK (residualB S b)).d n x)).val =
      delta (baseD S (adapt S b)) (intoBody S (residualB S b) n x).val := by
  let f := residualB S b
  have e : (ordinaryK f).d n x = (ordinaryAlgebra f).m (add_comm 1 n) (Dₕ S b) x -
      (ordinaryAlgebra f).m rfl (twist n x) (Dₕ S b) := by
    apply Subtype.ext
    change delta (D f) x.val = D f * x.val - (twist n x).val * D f
    rw [delta_apply,parity_twist n _ x.property]
    unfold twist
    split <;> rfl
  rw [e,map_sub,Submodule.coe_sub,into_mul,into_mul,into_parity,into_D,delta_apply]

#print axioms expand_D
#print axioms into_D
#print axioms into_d
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
