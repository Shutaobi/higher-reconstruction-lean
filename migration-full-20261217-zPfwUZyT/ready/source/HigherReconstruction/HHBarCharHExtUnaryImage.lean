import HigherReconstruction.HHBarCharHExtUnaryOdd
import HigherReconstruction.HHBarCharHExtUnaryOrder
import HigherReconstruction.HHBarCharHExtUnaryNormalize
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

variable [CharZero k]
theorem on_words (Q : Layers k Y) (f : Exterior k I →ₗ[k] Y)
    (hm : ∀ x y, f (x*y)= f x*f y)
    (ht : ∀ i, f (theta k i) ∈ Q.tail 1) (w : List I) :
    f (wedge k w) ∈ Q.tail w.length := by
  induction w with
  | nil => exact Q.zero _
  | cons i w ih => rw [wedge_cons,hm,List.length_cons,add_comm]; exact Q.mul (ht i) ih

theorem on_exact (Q : Layers k Y) (f : Exterior k I →ₗ[k] Y)
    (hm : ∀ x y, f (x*y)= f x*f y)
    (ht : ∀ i, f (theta k i) ∈ Q.tail 1) {x : Exterior k I}
    (hx : x ∈ exactX k I a) : f x ∈ Q.tail a := by
  refine exact_induction (fun z => f z ∈ Q.tail a) hx ?_ ?_ ?_ ?_
  · intro w hw;rw [←hw];exact on_words Q f hm ht w
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz
  · intro r y hy
    rw [Algebra.smul_def,hm]
    have g := Q.mul (Q.zero (f (algebraMap (Periodic k) (Exterior k I) r))) hy
    rwa [zero_add] at g

variable [Fintype J] [DecidableEq J]

def evenMap (F : Total k (Exterior k I) (Exterior k J)) :
    Filtered (evenLayers k I) (evenLayers k J) where
  map := F.e.toLinearMap
  mul := F.mul
  preserve := fun h => on_exact (evenLayers k J) F.e.toLinearMap F.mul
    (fun i => from_positive (F.nil (letter_nil i))) h

open Clifford

theorem positiveC {z : Clifford k I} (h : IsNilpotent z) :
    z ∈ (oddLayers k I).tail 1 := by
  obtain ⟨hl,hr⟩ := (projection_zero _).mp ((nil_iff _).mp h)
  have l := length_tail (positive hl)
  have r := length_tail (positive hr)
  rw [← add_components z]
  apply Submodule.add_mem
  · refine (evenLayers k I).reduce (fun y => liftL y ∈ (oddLayers k I).tail 1) l ?_ ?_ ?_
    · intro n en y hy; exact (oddLayers k I).part en ⟨hy,Submodule.zero_mem _⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz
  · refine (evenLayers k I).reduce (fun y => liftR y ∈ (oddLayers k I).tail 1) r ?_ ?_ ?_
    · intro n en y hy; exact (oddLayers k I).part en ⟨Submodule.zero_mem _,hy⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

variable (F : Total k (Clifford k I) (Clifford k J))

theorem sends_base {x : Exterior k I} (hx : x ∈ exactX k I a) :
    F.e (base x) ∈ (oddLayers k J).tail a :=
  on_exact _ (F.e.toLinearMap.comp liftL) (fun y z =>
      show F.e (base (y*z)) = _ by rw [map_mul,F.mul];rfl)
    (fun i => positiveC (F.nil (left_nil (letter_nil i)))) hx

theorem sends_odd {x : Clifford k I} (hx : x ∈ exactC k I a) :
    F.e x ∈ (oddLayers k J).tail a := by
  have h := (oddLayers k J).mul (sends_base F hx.2) ((oddLayers k J).zero (F.e (Q k I)))
  rw [expand x,map_add,F.mul]
  exact Submodule.add_mem _ (sends_base F hx.1) h

def oddMap : Filtered (oddLayers k I) (oddLayers k J) where
  map := F.e.toLinearMap
  mul := F.mul
  preserve := fun h => sends_odd F h

#print axioms evenMap
#print axioms oddMap
end Unary
end HExt
end HigherReconstruction.Characteristic.K
