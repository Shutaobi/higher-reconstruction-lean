import HigherReconstruction.HHBarCharHExtForm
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

namespace Intrinsic
variable {B C : DiagonalDGA.Algebra.{u,v} k}
    {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]

namespace Form
variable (P : Form B X) (Q : Form C Y) (t : HEquiv B C)

theorem extend_inverse (x : X) : Q.extend P t.symm (P.extend Q t x) = x := by
  refine P.induction (fun a => Q.extend P t.symm (P.extend Q t a) = a) x ?_ ?_ ?_
  · intro m a
    rw [P.extend_read,Q.extend_read]
    change (P.read m ((t.e m).symm (t.e m a))).val = _
    rw [LinearEquiv.symm_apply_apply]
  · dsimp only;rw [map_zero,map_zero]
  · intro a b h g;rw [map_add,map_add,h,g]

def total : Total k X Y where
  e := { P.extend Q t with
    invFun := Q.extend P t.symm
    left_inv := P.extend_inverse Q t
    right_inv := Q.extend_inverse P t.symm }
  mul := P.extend_mul Q t

theorem sends {x : X} (h : x ∈ P.grade n) : P.extend Q t x ∈ Q.grade n := by
  have u := P.extend_weight Q t n ⟨x,h⟩
  change P.extend Q t x = _ at u
  rw [u]
  exact (Q.read n (t.e n ((P.read n).symm ⟨x,h⟩))).property

theorem grade_iff (x : X) : x ∈ P.grade n ↔ (P.total Q t).e x ∈ Q.grade n := by
  refine ⟨P.sends Q t,fun h => ?_⟩
  have e : Q.extend P t.symm (P.extend Q t x) ∈ P.grade n := Q.sends P t.symm h
  rwa [P.extend_inverse] at e

theorem preserves_unit : (P.total Q t).e 1 = 1 := by
  change P.extend Q t 1 = 1
  rw [← P.one,P.extend_read,t.one,Q.one]

include t in
theorem oddUnit : (∃ x : X, x ∈ P.grade 1 ∧ IsUnit x) ↔
    ∃ y : Y, y ∈ Q.grade 1 ∧ IsUnit y := by
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨_,(P.grade_iff Q t _).mp hx,((P.total Q t).units _).mp e⟩
  · rintro ⟨y,hy,e⟩
    obtain ⟨x,rfl⟩ := (P.total Q t).e.surjective y
    exact ⟨x,(P.grade_iff Q t _).mpr hy,((P.total Q t).units _).mpr e⟩

def tangent (D : Submodule k X) (E : Submodule k Y)
    (r : ∀ x, x ∈ D ↔ x ∈ P.grade 1 ∧ IsNilpotent x)
    (s : ∀ y, y ∈ E ↔ y ∈ Q.grade 1 ∧ IsNilpotent y) : Tangent D ≃ₗ[k] Tangent E :=
  (P.total Q t).tangent D E fun x => by
    rw [r,s,P.grade_iff Q t x,(P.total Q t).nil_iff]

#print axioms total
#print axioms oddUnit
#print axioms tangent
end Form
end Intrinsic
end HExt
end HigherReconstruction.Characteristic.K
