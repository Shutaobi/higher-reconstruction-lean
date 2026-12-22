import HigherReconstruction.HHBarCharHExtUnaryPure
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

def scale (k I : Type*) [Field k] : Exterior k I →ₐ[Periodic k] Exterior k I :=
  ExteriorAlgebra.map
    ((algebraMap k (Periodic k) 2) • (LinearMap.id : Module.End (Periodic k) (I → Periodic k)))

theorem scale_theta (i : I) : scale k I (theta k i) = (2:k) • theta k i := by
  rw [scale,theta,ExteriorAlgebra.map_apply_ι,LinearMap.smul_apply,LinearMap.id_apply,
    map_smul,IsScalarTower.algebraMap_smul]

theorem scale_wedge (w : List I) :
    scale k I (wedge k w) = ((2:k)^w.length) • wedge k w := by
  induction w with
  | nil => rw [List.length_nil,pow_zero,one_smul];exact map_one _
  | cons i w ih =>
    rw [wedge_cons,map_mul,scale_theta,ih,smul_mul_assoc,mul_smul_comm,smul_smul,
      List.length_cons,pow_succ']

theorem scale_exact {x : Exterior k I} (h : x ∈ exactX k I a) :
    scale k I x = ((2:k)^a) • x := by
  refine exact_induction (fun z => scale k I z = ((2:k)^a) • z) h ?_ ?_ ?_ ?_
  · intro w e; rw [←e,scale_wedge]
  · dsimp only;rw [map_zero,smul_zero]
  · intro x y hx hy;rw [map_add,hx,hy,smul_add]
  · intro r x hx
    rw [map_smul,hx,←IsScalarTower.algebraMap_smul (Periodic k) ((2:k)^a) x,
      ← IsScalarTower.algebraMap_smul (Periodic k) ((2:k)^a) (r • x),smul_comm]

theorem two_inj (k : Type*) [Field k] [CharZero k] : Function.Injective (fun a : ℕ => (2:k)^a) := by
  intro m n h
  apply Nat.pow_right_injective (le_refl 2)
  apply Nat.cast_injective (R:=k)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact h

theorem exact_independent [CharZero k] : iSupIndep (exactX k I) :=
  eigen_independent ((scale k I).toLinearMap.restrictScalars k) _ (two_inj k)
    _ (fun _ _ h => scale_exact h)

theorem exact_decompose (x : Exterior k I) : x ∈ ⨆ a, exactX k I a := by
  refine Residual.axes (fun z => z ∈ ⨆ a,exactX k I a) ?_ ?_ ?_ ?_ x
  · exact (le_iSup (exactX k I) 0) (in_exact [])
  · intro u v h g;exact Submodule.add_mem _ h g
  · intro r u h
    refine Submodule.iSup_induction (exactX k I)
      (motive:=fun y => r • y ∈ ⨆ a,exactX k I a) h ?_ ?_ ?_
    · intro n y hy; exact (le_iSup (exactX k I) n) (over r hy)
    · dsimp only;rw [smul_zero];exact Submodule.zero_mem _
    · intro v w hv hw;rw [smul_add];exact Submodule.add_mem _ hv hw
  · intro i u h
    refine Submodule.iSup_induction (exactX k I)
      (motive:=fun y => theta k i*y ∈ ⨆ a,exactX k I a) h ?_ ?_ ?_
    · intro n y hy; exact (le_iSup (exactX k I) (1+n)) (exact_mul (letter_exact i) hy)
    · dsimp only;rw [mul_zero];exact Submodule.zero_mem _
    · intro v w hv hw;rw [mul_add];exact Submodule.add_mem _ hv hw

def evenLayers (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Layers k (Exterior k I) where
  slice := exactX k I
  split := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top exact_independent
    (top_unique fun x _ => exact_decompose x)
  times := exact_mul

#print axioms exact_independent
#print axioms evenLayers
end Unary
end HExt
end HigherReconstruction.Characteristic.K
