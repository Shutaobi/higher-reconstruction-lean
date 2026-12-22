import HigherReconstruction.HHBarCharHExtUnaryLayers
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

/-- Bound-preserving k-linear ring maps between split graded algebras. -/
structure Filtered (P : Layers k X) (Q : Layers k Y) where
  map : X →ₗ[k] Y
  mul : ∀ x y, map (x*y) = map x * map y
  preserve : ∀ {a x}, x ∈ P.slice a → map x ∈ Q.tail a

namespace Filtered
variable {P : Layers k X} {Q : Layers k Y} (F : Filtered P Q)

theorem sends (h : x ∈ P.tail a) : F.map x ∈ Q.tail a := by
  refine P.reduce (fun v => F.map v ∈ Q.tail a) h ?_ ?_ ?_
  · intro n e v hv; exact Q.drop e (F.preserve hv)
  · dsimp only;rw [map_zero]; exact Submodule.zero_mem _
  · intro r s hr hs;rw [map_add]; exact Submodule.add_mem _ hr hs

def component (a : ℕ) : P.slice a →ₗ[k] Y :=
  (Q.project a).comp (F.map.comp (P.slice a).subtype)

/-- The strict leading comparison in the chosen exterior-order splitting. -/
def lead : X →ₗ[k] Y :=
  (DirectSum.toModule k ℕ Y F.component).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P.slice) P.split).symm.toLinearMap

theorem lead_apply (h : x ∈ P.slice a) : F.lead x = Q.project a (F.map x) := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap P.slice) P.split
  let z : P.slice a := ⟨x,h⟩
  let w := DirectSum.lof k ℕ (fun i => P.slice i) a z
  have e : s w = x := DirectSum.coeLinearMap_of P.slice a z
  change DirectSum.toModule k ℕ Y F.component (s.symm x) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  rfl

theorem lead_mem (h : x ∈ P.slice a) : F.lead x ∈ Q.slice a := by
  rw [F.lead_apply h]
  exact Q.project_mem _ _

theorem higher (h : x ∈ P.slice a) : F.map x - F.lead x ∈ Q.tail (a+1) := by
  rw [F.lead_apply h]
  exact Q.remainder (F.preserve h)

theorem lead_unique (h : x ∈ P.slice a) {u : Y} (hu : u ∈ Q.slice a)
    (e : F.map x - u ∈ Q.tail (a+1)) : F.lead x = u := by
  rw [F.lead_apply h]
  exact Q.identify (F.preserve h) hu e

theorem lead_product (hx : x ∈ P.slice a) (hy : y ∈ P.slice b) :
    F.lead (x*y) = F.lead x * F.lead y := by
  refine F.lead_unique (P.times hx hy) (Q.times (F.lead_mem hx) (F.lead_mem hy)) ?_
  have l := Q.mul (F.higher hx) (F.preserve hy)
  have r := Q.mul (Q.part le_rfl (F.lead_mem hx)) (F.higher hy)
  rw [show a+1+b=a+b+1 by omega] at l
  rw [show a+(b+1)=a+b+1 by omega] at r
  rw [F.mul,show F.map x*F.map y-F.lead x*F.lead y =
    (F.map x-F.lead x)*F.map y + F.lead x*(F.map y-F.lead y) by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]]
  exact Submodule.add_mem _ l r

theorem lead_mul (x y : X) : F.lead (x*y) = F.lead x * F.lead y := by
  refine P.all (fun u => F.lead (u*y) = F.lead u * F.lead y) x ?_ ?_ ?_
  · intro a u hu
    refine P.all (fun v => F.lead (u*v) = F.lead u * F.lead v) y ?_ ?_ ?_
    · intro b v hv; exact F.lead_product hu hv
    · dsimp only;rw [mul_zero,map_zero,mul_zero]
    · intro v w h g;rw [mul_add,map_add,h,g,map_add,mul_add]
  · dsimp only;rw [zero_mul,map_zero,zero_mul]
  · intro v w h g;rw [add_mul,map_add,h,g,map_add,add_mul]

#print axioms higher
#print axioms lead_mul
end Filtered
end Unary
end HExt
end HigherReconstruction.Characteristic.K
