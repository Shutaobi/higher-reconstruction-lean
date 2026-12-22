import HigherReconstruction.HHBarCharResidualCoordinates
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

variable {R R' : Type*} [CommRing R] [CommRing R']
abbrev laurent (φ : R →+* R') : Periodic R →+* Periodic R' :=
  AddMonoidAlgebra.mapRangeRingHom ℤ φ
abbrev inlineL (k : Type*) [Field k] (S : Finset I) : Target k (Rest S) →+* Target k I :=
  laurent (inlineP k S).toRingHom
abbrev shrinkL (k : Type*) [Field k] (S : Finset I) : Target k I →+* Target k (Rest S) :=
  laurent (shrinkP k S).toRingHom

theorem laurent_apply (φ : R →+* R') (a : Periodic R) (q : ℤ) :
    laurent φ a q = φ (a q) := by
  rw [laurent,AddMonoidAlgebra.mapRangeRingHom_apply]

theorem laurent_single (φ : R →+* R') (a : R) (q : ℤ) :
    laurent φ (AddMonoidAlgebra.single q a) = AddMonoidAlgebra.single q (φ a) := by
  apply Finsupp.ext
  intro l
  rw [laurent_apply,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply]
  split <;> simp

theorem shrink_inlineL (a : Target k (Rest S)) :
    shrinkL k S (inlineL k S a) = a := by
  apply Finsupp.ext
  intro q
  rw [shrinkL,inlineL,laurent_apply,laurent_apply]
  exact shrink_inline _

theorem inline_shrinkL (a : Target k I) (q : ℤ) :
    inlineL k S (shrinkL k S a) q = FormalCoordinateErasure.erase S (a q) := by
  rw [shrinkL,inlineL,laurent_apply,laurent_apply]
  exact inline_shrink _

theorem inline_parameter (a : k) :
    inlineL k S (parameter (Rest S) a) = parameter I a := by
  rw [parameter,inlineL,laurent_single]
  exact congrArg (AddMonoidAlgebra.single (0:ℤ)) ((inlineP k S).commutes a)

theorem inline_u (d : ℤ) : inlineL k S (uPow k (Rest S) d) = uPow k I d := by
  rw [uPow,uPow,inlineL,laurent_single,map_one]

theorem laurent_grade (φ : R →+* R') (f : DiagonalMixed.End R I) (h : wt n f) :
    wt n (changeRing I (laurent φ) f) := by
  intro a d q hq
  change coeffs (changeRing I (laurent φ) f) a d q = _
  rw [change_coeffs,laurent_apply,show coeffs f a d q=0 from h a d q hq,map_zero]

theorem fixed_up (hi : i ∈ S) (a : Target k (Rest S)) :
    eraseL k i (inlineL k S a) = inlineL k S a := by
  apply Finsupp.ext
  intro q
  rw [eraseL_apply,inlineL,laurent_apply]
  exact erase_inline hi _

#print axioms laurent_grade
#print axioms fixed_up
#print axioms inline_parameter
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
