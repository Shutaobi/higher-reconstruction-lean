import HigherReconstruction.HHBarCharHExtUnaryCells
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false
variable [CharZero k] [Fintype J] [DecidableEq J]

abbrev evenGL (L : Strict (evenWeights k I) (evenWeights k J)) : (I → k) ≃ₗ[k] (J → k) :=
  (evenCell k I).change (evenCell k J) L

abbrev evenScalar (L : Strict (evenWeights k I) (evenWeights k J)) : kˣ :=
  (evenCell k I).scalar (evenCell k J) L

theorem even_formula (L : Strict (evenWeights k I) (evenWeights k J)) :
    (∀ v, L.e (sectionOne v) = sectionOne (evenGL L v)) ∧
    (∀ v, L.e.symm (sectionOne v) = sectionOne ((evenGL L).symm v)) ∧
    L.e (U k I) = (evenScalar L).val • U k J ∧
    L.e.symm (U k J) = ((evenScalar L)⁻¹).val • U k I :=
  ⟨(evenCell k I).forward (evenCell k J) L,(evenCell k I).backward (evenCell k J) L,
    (evenCell k I).send (evenCell k J) L,(evenCell k I).undo (evenCell k J) L⟩

open Clifford

abbrev oddGL (L : Strict (oddWeights k I) (oddWeights k J)) : (I → k) ≃ₗ[k] (J → k) :=
  (oddCell k I).change (oddCell k J) L

abbrev lambda (L : Strict (oddWeights k I) (oddWeights k J)) : kˣ :=
  (oddCell k I).scalar (oddCell k J) L

theorem odd_formula (L : Strict (oddWeights k I) (oddWeights k J)) :
    (∀ v, L.e (base (sectionOne v)) = base (sectionOne (oddGL L v))) ∧
    (∀ v, L.e.symm (base (sectionOne v)) = base (sectionOne ((oddGL L).symm v))) ∧
    L.e (Q k I) = (lambda L).val • Q k J ∧
    L.e.symm (Q k J) = ((lambda L)⁻¹).val • Q k I ∧
    L.e (base (U k I)) = (lambda L).val^2 • base (U k J) ∧
    L.e.symm (base (U k J)) = ((lambda L)⁻¹).val^2 • base (U k I) := by
  have f : L.e (Q k I) = (lambda L).val • Q k J := (oddCell k I).send (oddCell k J) L
  have g : L.e.symm (Q k J) = ((lambda L)⁻¹).val • Q k I := (oddCell k I).undo (oddCell k J) L
  refine ⟨(oddCell k I).forward (oddCell k J) L,(oddCell k I).backward (oddCell k J) L,f,g,?_,?_⟩
  · rw [U,← Clifford.square,L.mul,f,scaled_square]
  · have h : L.e.symm (Q k J * Q k J) = L.e.symm (Q k J) * L.e.symm (Q k J) :=
      L.symm.mul _ _
    rw [U,← Clifford.square,h,g,scaled_square]

#print axioms even_formula
#print axioms odd_formula
end Unary
end HExt
end HigherReconstruction.Characteristic.K
