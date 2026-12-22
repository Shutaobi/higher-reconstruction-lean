import HigherReconstruction.HHBarCharResidualVacuum
import HigherReconstruction.DiagonalTensorDGA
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

variable (S : Finset I) (f : Rest S → P k (Rest S))

theorem into_one : (intoBody S f 0 (ordinaryAlgebra f).u).val = 1 := by
  have h : (1 : ordinary k I) ∈ body k S S 0 := by
    rw [body_core]
    exact Compression.unit_start k S
  apply body_inj S (intoBody S f 0 (ordinaryAlgebra f).u).property h
  rw [entry,mul_one]
  exact expand_unit S

theorem into_mul (e : p+q=n) (x : (ordinaryK f).X p) (z : (ordinaryK f).X q) :
    (intoBody S f n ((ordinaryAlgebra f).m e x z)).val =
      (intoBody S f p x).val * (intoBody S f q z).val := by
  subst n
  refine body_inj S (intoBody S f _ _).property
    (body_mul (intoBody S f _ x).property (intoBody S f _ z).property) ?_
  rw [entry,body_product S (intoBody S f _ x).property (intoBody S f _ z).property,
    entry,entry]
  exact expand_mul x.val z.val

theorem into_parity (x : (ordinaryK f).X n) :
    (intoBody S f n (twist n x)).val = parity (intoBody S f n x).val := by
  rw [parity_twist n _ (intoBody S f n x).property.1.1]
  unfold twist
  split
  · rfl
  · rw [map_neg];rfl

theorem into_period (d : ℤ) (e : 2*d+p=n) (x : (ordinaryK f).X p)
    (z : (ordinaryK f).X n) (hz : z.val = uPow k (Rest S) d • x.val) :
    (intoBody S f n z).val = uPow k I d • (intoBody S f p x).val := by
  subst n
  have hu : uPow k I d • (intoBody S f p x).val ∈ body k S S (2*d+p) := by
    have h := (intoBody S f p x).property
    refine ⟨u_action d h.1,?_⟩
    intro i hi
    rw [map_smul,h.2 i hi,smul_zero]
  refine body_inj S (intoBody S f _ z).property hu ?_
  rw [entry,hz,expand_period,mul_smul_comm,entry]

#print axioms into_one
#print axioms into_mul
#print axioms into_period
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
