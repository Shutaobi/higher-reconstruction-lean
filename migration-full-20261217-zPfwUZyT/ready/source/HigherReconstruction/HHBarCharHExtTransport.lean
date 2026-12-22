import HigherReconstruction.HHBarCharHExtSquare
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
variable {A B : Type*} [Ring A] [Ring B] [Module k A] [Module k B]

structure Total (k : Type*) [Field k] (A B : Type*) [Ring A] [Ring B] [Module k A] [Module k B] where
  e : A ≃ₗ[k] B
  mul : ∀ x y, e (x*y)=e x * e y

namespace Total
variable (F : Total k A B)

def symm : Total k B A where
  e := F.e.symm
  mul x y := by
    apply F.e.injective
    rw [LinearEquiv.apply_symm_apply,F.mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def ring : A ≃+* B := { F.e.toAddEquiv with map_mul' := F.mul }

theorem nil {x : A} (h : IsNilpotent x) : IsNilpotent (F.e x) := by
  obtain ⟨m,e⟩ := h
  change IsNilpotent (F.ring x)
  exact ⟨m,by rw [← map_pow,e,map_zero]⟩

theorem nil_iff (x : A) : IsNilpotent x ↔ IsNilpotent (F.e x) := by
  refine ⟨F.nil,fun h => ?_⟩
  have t : IsNilpotent (F.e.symm (F.e x)) := F.symm.nil h
  rwa [LinearEquiv.symm_apply_apply] at t

theorem units (x : A) : IsUnit x ↔ IsUnit (F.e x) := by
  refine ⟨fun h => h.map F.ring,fun h => ?_⟩
  have t : IsUnit (F.e.symm (F.e x)) := h.map F.symm.ring
  rwa [LinearEquiv.symm_apply_apply] at t

theorem send {x : A} (h : x ∈ square k A) : F.e x ∈ square k B := by
  refine square_map F.e.toLinearMap ?_ h
  intro y z hy hz
  change F.e (y*z) ∈ _
  rw [F.mul]
  exact times (F.nil hy) (F.nil hz)

theorem pairs (x : A) : x ∈ square k A ↔ F.e x ∈ square k B := by
  refine ⟨F.send,fun h => ?_⟩
  have t : F.e.symm (F.e x) ∈ square k A := F.symm.send h
  rwa [LinearEquiv.symm_apply_apply] at t

def tangent (D : Submodule k A) (E : Submodule k B)
    (preserve : ∀ x, x ∈ D ↔ F.e x ∈ E) : Tangent D ≃ₗ[k] Tangent E := by
  have he : D.map F.e.toLinearMap = E := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x,hx,rfl⟩;exact (preserve _).mp hx
    · intro h
      obtain ⟨x,rfl⟩ := F.e.surjective y
      exact ⟨x,(preserve _).mpr h,rfl⟩
  let g : D ≃ₗ[k] E := F.e.ofSubmodules D E he
  have star (x : D) : x ∈ (square k A).comap D.subtype ↔ g x ∈ (square k B).comap E.subtype :=
    F.pairs x.val
  refine Submodule.Quotient.equiv _ _ g ?_
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩;exact (star _).mp hx
  · intro h
    obtain ⟨x,rfl⟩ := g.surjective y
    exact ⟨x,(star _).mpr h,rfl⟩

#print axioms tangent
#print axioms units
end Total
end Intrinsic
end HExt
end HigherReconstruction.Characteristic.K
