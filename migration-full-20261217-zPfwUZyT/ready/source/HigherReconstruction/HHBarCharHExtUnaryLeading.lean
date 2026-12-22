import HigherReconstruction.HHBarCharHExtUnaryImage
import HigherReconstruction.HHBarCharHExtUnaryJoint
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
/-- A strictly homogeneous normalization and the actual tail estimate;
the latter is a consequence, not an input to an unmarked comparison. -/
structure Normal {P : Layers k X} {Q : Layers k Y} (D : Weights P) (E : Weights Q)
    (F : Total k X Y) extends Strict D E where
  linear : ∀ {a x}, x ∈ P.slice a → F.e x-e x ∈ Q.tail (a+1)
  unipotent : ∀ {a x}, x ∈ P.tail a → e.symm (F.e x)-x ∈ P.tail (a+1)

namespace Normal
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    {F : Total k X Y}

def ofFiltered (g : Filtered P Q) (r : Filtered Q P)
    (s : g.map = F.e.toLinearMap) (u : r.map = F.e.symm.toLinearMap)
    (t : ∀ n z, z ∈ D.w n ↔ F.e z ∈ E.w n) : Normal D E F := by
  have fg : ∀ y, g.map (r.map y)=y := by
    intro y;rw [s,u];exact F.e.apply_symm_apply _
  have gf : ∀ x, r.map (g.map x)=x := by
    intro x;rw [s,u];exact F.e.symm_apply_apply _
  let l := Strict.ofFiltered (D:=D) (E:=E) g r fg gf (by rw [s];exact t)
  refine ⟨l,?_,?_⟩
  · intro a x hx
    have h := g.higher hx
    rw [s] at h
    exact h
  · intro a x hx
    have h : r.lead (g.map x)-x ∈ P.tail (a+1) := g.raise r gf hx
    rw [s] at h
    exact h

def unary (N : Normal D E F) : Module.End k X :=
  N.e.symm.toLinearMap.comp F.e.toLinearMap

theorem raises (N : Normal D E F) (hx : x ∈ P.tail a) :
    N.unary x-x ∈ P.tail (a+1) := N.unipotent hx

end Normal

variable [CharZero k] [Fintype J] [DecidableEq J]

def evenNormal (F : Total k (Exterior k I) (Exterior k J))
    (t : ∀ n x, x ∈ piece k I n ↔ F.e x ∈ piece k J n) :
    Normal (evenWeights k I) (evenWeights k J) F :=
  Normal.ofFiltered (evenMap F) (evenMap F.symm) rfl rfl t

def oddNormal (F : Total k (Clifford k I) (Clifford k J))
    (t : ∀ n x, x ∈ Clifford.grade k I n ↔ F.e x ∈ Clifford.grade k J n) :
    Normal (oddWeights k I) (oddWeights k J) F :=
  Normal.ofFiltered (oddMap F) (oddMap F.symm) rfl rfl t

#print axioms evenNormal
#print axioms oddNormal
end Unary
end HExt
end HigherReconstruction.Characteristic.K
