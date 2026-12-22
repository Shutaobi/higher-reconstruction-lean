import HigherReconstruction.HHBarCharHExtOdd
import HigherReconstruction.HHBarCharHExtDirect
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

namespace Clifford

instance : Module k (Clifford k I) := inferInstanceAs (Module k (Exterior k I × Exterior k I))

@[simp] theorem fst_smul (a : k) (x : Clifford k I) : (a • x).fst = a • x.fst := rfl
@[simp] theorem snd_smul (a : k) (x : Clifford k I) : (a • x).snd = a • x.snd := rfl

def grade (k I : Type*) [Field k] [Fintype I] [DecidableEq I] (n : ℤ) : Submodule k (Clifford k I) where
  carrier := {x | weight n x}
  zero_mem' := ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨Submodule.add_mem _ hx.1 hy.1,Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' := by
    intro a x hx
    exact ⟨Submodule.smul_mem _ a hx.1,Submodule.smul_mem _ a hx.2⟩

def presentation (k I : Type*) [Field k] [Fintype I] [DecidableEq I] (n : ℤ) :
    oddPiece k I n ≃ₗ[k] grade k I n where
  toFun z := ⟨assemble z,assembled⟩
  invFun z := (⟨z.val.fst,z.property.1⟩,⟨z.val.snd,z.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftL : Exterior k I →ₗ[k] Clifford k I where
  toFun := base
  map_add' _ _ := map_add _ _ _
  map_smul' a _ := ext rfl (smul_zero a).symm

def liftR : Exterior k I →ₗ[k] Clifford k I where
  toFun x := pair 0 x
  map_add' _ _ := ext (zero_add _).symm rfl
  map_smul' a _ := ext (smul_zero a).symm rfl

theorem liftR_eq (x : Exterior k I) : liftR x = base x * Q k I := by
  change pair 0 x = _
  apply ext <;> simp [Q,fst_mul,snd_mul]

theorem add_components (x : Clifford k I) :
    liftL x.fst + liftR x.snd = x := by
  rw [liftR_eq]
  exact (expand x).symm

theorem decompose (x : Clifford k I) : x ∈ ⨆ n, grade k I n := by
  have a (z : Exterior k I) : liftL z ∈ ⨆ n, grade k I n := by
    refine Submodule.iSup_induction (piece k I)
      (motive:=fun y => liftL y ∈ ⨆ n,grade k I n) (HExt.decompose z) ?_ ?_ ?_
    · intro n y h; exact (le_iSup (grade k I) n) ⟨h,Submodule.zero_mem _⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro v w hv hw;rw [map_add liftL];exact Submodule.add_mem _ hv hw
  have c (z : Exterior k I) : liftR z ∈ ⨆ n, grade k I n := by
    refine Submodule.iSup_induction (piece k I)
      (motive:=fun y => liftR y ∈ ⨆ n,grade k I n) (HExt.decompose z) ?_ ?_ ?_
    · intro n y h
      refine (le_iSup (grade k I) (n+1)) ⟨Submodule.zero_mem _,?_⟩
      change y ∈ piece k I (n+1-1)
      rwa [add_sub_cancel_right]
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro v w hv hw;rw [map_add liftR];exact Submodule.add_mem _ hv hw
  rw [← add_components x]
  exact Submodule.add_mem _ (a _) (c _)

#print axioms presentation
#print axioms decompose
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
