import HigherReconstruction.HHBarCharHExtUnaryOdd
import HigherReconstruction.HHBarCharHExtUnaryWeights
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
theorem jointX {x : Exterior k I} (h : x ∈ piece k I n) :
    x ∈ ⨆ a, exactX k I a ⊓ piece k I n := by
  refine HExt.induction (fun m z => z ∈ ⨆ a,exactX k I a ⊓ piece k I m) ?_ ?_ ?_ h
  · intro m r hr
    exact (le_iSup (fun a => exactX k I a ⊓ piece k I m) 0) ⟨scalars r,piece_laurent hr⟩
  · intro m u v hu hv; exact Submodule.add_mem _ hu hv
  · intro m i y hy
    refine Submodule.iSup_induction (fun a => exactX k I a ⊓ piece k I (m-1))
      (motive:=fun v => theta k i*v ∈ ⨆ a,exactX k I a ⊓ piece k I m) hy ?_ ?_ ?_
    · intro a v hv
      refine (le_iSup (fun b => exactX k I b ⊓ piece k I m) (1+a))
        ⟨exact_mul (letter_exact i) hv.1,?_⟩
      have s := piece_mul (theta_one i) hv.2
      rwa [show 1+(m-1)=m by omega] at s
    · dsimp only;rw [mul_zero]; exact Submodule.zero_mem _
    · intro v w hv hw;rw [mul_add];exact Submodule.add_mem _ hv hw

open Clifford

theorem jointC {x : Clifford k I} (h : x ∈ grade k I n) :
    x ∈ ⨆ a, exactC k I a ⊓ grade k I n := by
  rw [← add_components x]
  apply Submodule.add_mem
  · refine Submodule.iSup_induction (fun a => exactX k I a ⊓ piece k I n)
      (motive:=fun z => liftL z ∈ ⨆ a, exactC k I a ⊓ grade k I n) (jointX h.1) ?_ ?_ ?_
    · intro a u hu
      exact (le_iSup (fun b => exactC k I b ⊓ grade k I n) a)
        ⟨⟨hu.1,Submodule.zero_mem _⟩,⟨hu.2,Submodule.zero_mem _⟩⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz
  · refine Submodule.iSup_induction (fun a => exactX k I a ⊓ piece k I (n-1))
      (motive:=fun z => liftR z ∈ ⨆ a, exactC k I a ⊓ grade k I n) (jointX h.2) ?_ ?_ ?_
    · intro a u hu
      exact (le_iSup (fun b => exactC k I b ⊓ grade k I n) a)
        ⟨⟨Submodule.zero_mem _,hu.1⟩,⟨Submodule.zero_mem _,hu.2⟩⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

variable [CharZero k]

def evenWeights (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Weights (evenLayers k I) where
  w := piece k I
  direct := HExt.internal
  joint := jointX

def oddWeights (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Weights (oddLayers k I) where
  w := grade k I
  direct := Clifford.internal
  joint := jointC

#print axioms evenWeights
#print axioms oddWeights
end Unary
end HExt
end HigherReconstruction.Characteristic.K
