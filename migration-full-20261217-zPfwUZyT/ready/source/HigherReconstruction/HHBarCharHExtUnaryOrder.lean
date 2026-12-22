import HigherReconstruction.HHBarCharHExtUnaryDilate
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

theorem tail_over (r : Periodic k) {x : Exterior k I} (h : x ∈ (evenLayers k I).tail a) :
    r • x ∈ (evenLayers k I).tail a := by
  refine (evenLayers k I).reduce (fun y => r • y ∈ (evenLayers k I).tail a) h ?_ ?_ ?_
  · intro n hn y hy;exact (evenLayers k I).part hn (over r hy)
  · dsimp only;rw [smul_zero];exact Submodule.zero_mem _
  · intro u v hu hv;rw [smul_add];exact Submodule.add_mem _ hu hv

theorem tail_length {x : Exterior k I} (h : x ∈ (evenLayers k I).tail a) : lengthAt a x := by
  refine (evenLayers k I).reduce (lengthAt a) h ?_ ?_ (fun _ _ => lengthAt.add)
  · intro n hn y hy;exact Point.decrease _ hn (exact_length hy)
  · rw [lengthAt,map_zero];exact Submodule.zero_mem _

theorem length_tail {x : Exterior k I} (h : lengthAt a x) : x ∈ (evenLayers k I).tail a := by
  have h' : ∀ z ∈ Point.E (dual k I) a, ∃ y : Exterior k I,
      reg k I y=z ∧ y ∈ (evenLayers k I).tail a := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨w,e,rfl⟩ := u
      exact ⟨wedge k w,reg_wedge w,(evenLayers k I).part e (in_exact w)⟩
    | zero => exact ⟨0,map_zero _,Submodule.zero_mem _⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨x,rfl,hx⟩ := hu
      obtain ⟨y,rfl,hy⟩ := hv
      exact ⟨x+y,map_add _ _ _,Submodule.add_mem _ hx hy⟩
    | smul r _ _ hu =>
      obtain ⟨x,rfl,hx⟩ := hu
      exact ⟨r • x,map_smul _ _ _,tail_over r hx⟩
  obtain ⟨y,e,hy⟩ := h' _ h
  exact (show y=x from faithful e) ▸ hy

theorem from_positive {x : Exterior k I} (h : IsNilpotent x) :
    x ∈ (evenLayers k I).tail 1 := length_tail (positive ((wedge_nil_iff _).mp h))

theorem sq (L : Layers k X) (f : ∀ x, IsNilpotent x → x ∈ L.tail 1) :
    Intrinsic.square k X ≤ L.tail 2 :=
  Submodule.span_le.mpr (fun z ⟨r,s,hr,hs,e⟩ => by
    rw [←e]; exact L.mul (a:=1) (b:=1) (x:=r) (y:=s) (f _ hr) (f _ hs))

theorem tail_square {x : Exterior k I} (h : x ∈ Intrinsic.square k (Exterior k I)) :
    x ∈ (evenLayers k I).tail 2 := sq (evenLayers k I) (fun _ => from_positive) h

theorem outside {x : Exterior k I} (hx : x ∈ exactX k I a)
    (e : Fintype.card I < a) : x=0 := (exact_length hx).out e

#print axioms tail_length
#print axioms length_tail
#print axioms tail_square
end Unary
end HExt
end HigherReconstruction.Characteristic.K
