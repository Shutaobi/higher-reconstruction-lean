import HigherReconstruction.HHBarCharHExtUnaryEigen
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

/-- Pure exterior counts over k, with their multiplicative filtration.
No quotient maps or matrix entries of the comparison are supplied. -/
structure Layers (k : Type*) [Field k] (X : Type*) [Ring X] [Module k X] where
  slice : ℕ → Submodule k X
  split : DirectSum.IsInternal slice
  times : ∀ {a b x y}, x ∈ slice a → y ∈ slice b → x*y ∈ slice (a+b)

namespace Layers
variable (P : Layers k X)

def tail (a : ℕ) : Submodule k X := ⨆ m, ⨆ _ : a≤m, P.slice m

theorem part (e : a≤b) : P.slice b ≤ P.tail a :=
  le_iSup_of_le b (le_iSup_of_le e le_rfl)

theorem drop (e : a≤b) : P.tail b ≤ P.tail a :=
  iSup_le fun _ => iSup_le fun h => P.part (e.trans h)

theorem zero (x : X) : x ∈ P.tail 0 :=
  (show (⊤ : Submodule k X) ≤ P.tail 0 by
    rw [← P.split.submodule_iSup_eq_top]
    exact iSup_le fun _ => P.part (Nat.zero_le _)) (Submodule.mem_top)

theorem all (T : X → Prop) (z : X)
    (u : ∀ n x, x ∈ P.slice n → T x) (o : T 0)
    (f : ∀ x y, T x → T y → T (x+y)) : T z := by
  have hz : z ∈ ⨆ n,P.slice n := by rw [P.split.submodule_iSup_eq_top];trivial
  exact Submodule.iSup_induction P.slice (motive:=T) hz u o f

theorem reduce (T : X → Prop) (h : x ∈ P.tail a)
    (u : ∀ n, a ≤ n → ∀ z ∈ P.slice n, T z) (o : T 0)
    (f : ∀ x y, T x → T y → T (x+y)) : T x := by
  refine Submodule.iSup_induction (fun m => ⨆ (_ : a≤m), P.slice m)
    (motive:=T) h ?_ o f
  intro m z hz
  exact Submodule.iSup_induction (fun _ : a≤m => P.slice m)
    (motive:=T) hz (u m) o f

theorem mul (hx : x ∈ P.tail a) (hy : y ∈ P.tail b) : x*y ∈ P.tail (a+b) := by
  refine P.reduce (fun u => u*y ∈ P.tail (a+b)) hx ?_ ?_ ?_
  · intro m hm u hu
    refine P.reduce (fun v => u*v ∈ P.tail (a+b)) hy ?_ ?_ ?_
    · intro n hn v hv;exact P.part (Nat.add_le_add hm hn) (P.times hu hv)
    · dsimp only;rw [mul_zero];exact Submodule.zero_mem _
    · intro r s h g;rw [mul_add];exact Submodule.add_mem _ h g
  · dsimp only;rw [zero_mul];exact Submodule.zero_mem _
  · intro r s h g;rw [add_mul];exact Submodule.add_mem _ h g

theorem separate (hx : x ∈ P.slice a) (h : x ∈ P.tail (a+1)) : x=0 := by
  apply Submodule.disjoint_def.mp (P.split.submodule_iSupIndep a) x hx
  exact (show P.tail (a+1) ≤ ⨆ b, ⨆ (_ : b≠a), P.slice b from
    iSup_le (fun m => iSup_le fun h => le_iSup_of_le m
      (le_iSup_of_le (show m≠a by omega) le_rfl))) h

def project (a : ℕ) : Module.End k X :=
  (DirectSum.toModule k ℕ X (fun m => if m=a then (P.slice m).subtype else 0)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P.slice) P.split).symm.toLinearMap

theorem project_slice (a : ℕ) (h : x ∈ P.slice b) :
    P.project a x = if b=a then x else 0 := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap P.slice) P.split
  let z : P.slice b := ⟨x,h⟩
  let w := DirectSum.lof k ℕ (fun i => P.slice i) b z
  have e : s w = x := DirectSum.coeLinearMap_of P.slice b z
  change DirectSum.toModule k ℕ X _ (s.symm x) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  split <;> rfl

theorem project_mem (a : ℕ) (x : X) : P.project a x ∈ P.slice a := by
  refine P.all (fun y => P.project a y ∈ P.slice a) x ?_ ?_ ?_
  · intro m y hy;rw [P.project_slice a hy];split
    · next e => rwa [←e]
    · exact Submodule.zero_mem _
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

theorem remainder (hx : x ∈ P.tail a) : x - P.project a x ∈ P.tail (a+1) := by
  refine P.reduce (fun y => y-P.project a y ∈ P.tail (a+1)) hx ?_ ?_ ?_
  · intro m hm y hy;rw [P.project_slice a hy];split
    · rw [sub_self];exact Submodule.zero_mem _
    · rw [sub_zero]; exact P.part (show a+1≤m by omega) hy
  · dsimp only;rw [map_zero,sub_self];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add,add_sub_add_comm];exact Submodule.add_mem _ hy hz

theorem identify (hx : x ∈ P.tail a) (hy : y ∈ P.slice a)
    (h : x-y ∈ P.tail (a+1)) : P.project a x = y := by
  apply sub_eq_zero.mp
  apply P.separate (Submodule.sub_mem _ (P.project_mem a x) hy)
  have e := Submodule.sub_mem _ h (P.remainder hx)
  rwa [sub_sub_sub_cancel_left] at e

#print axioms identify
#print axioms mul
end Layers
end Unary
end HExt
end HigherReconstruction.Characteristic.K
