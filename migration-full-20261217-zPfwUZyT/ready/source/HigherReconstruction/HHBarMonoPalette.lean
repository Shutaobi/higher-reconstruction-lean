import HigherReconstruction.HHBarCharHExtUnaryBar
import HigherReconstruction.HHBarUnfoldIso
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

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-!
## Actual parity labels for §3.1

Choose a linearly independent family of *individual exterior monomials*,
including 1, spanning all unshifted words over k. The ambient ring is already
the Laurent exterior algebra; no evaluation u=1 or period marking is used.
-/

theorem wedge_degree (v : List I) : wedge k v ∈ piece k I (v.length:ℤ) := by
  induction v with
  | nil => exact piece_one
  | cons i v ih =>
    rw [wedge_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact piece_mul (theta_one i) ih

structure Palette (k : Type u) (I : Type v) [Field k] [Fintype I] [DecidableEq I] where
  S : Set (Exterior k I)
  ind : LinearIndepOn k id S
  unit : (1:Exterior k I) ∈ S
  word : S ⊆ Set.range (wedge (I:=I) k)
  span : Set.range (wedge (I:=I) k) ⊆ Submodule.span k S

namespace Palette

def choose (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] : Palette k I := by
  have h : LinearIndepOn k id {(1:Exterior k I)} := LinearIndepOn.singleton k one_ne
  have e : {(1:Exterior k I)} ⊆ Set.range (wedge (I:=I) k) := Set.singleton_subset_iff.mpr ⟨[],rfl⟩
  exact ⟨h.extend e, h.linearIndepOn_extend e, h.subset_extend e (Set.mem_singleton _),
    h.extend_subset e, h.subset_span_extend e⟩

variable (P : Palette k I)

def repr (i : P.S) : List I := Classical.choose (P.word i.property)

def size (i : P.S) : ℕ := (P.repr i).length

def g (i : P.S) : ℤ := (P.size i:ℤ)-1

def u : P.S := ⟨1,P.unit⟩

theorem word_eq (i : P.S) : wedge k (P.repr i) = i.val :=
  Classical.choose_spec (P.word i.property)

theorem order (i : P.S) : i.val ∈ exactX k I (P.size i) := by
  have h := in_exact (k:=k) (P.repr i)
  rwa [P.word_eq] at h

theorem weight (i : P.S) : i.val ∈ piece k I (P.size i:ℤ) := by
  have h := wedge_degree (k:=k) (P.repr i)
  rwa [P.word_eq] at h

/-- Coordinate on the span of our monomials, linearly extended to the ambient
ring. Used only to prove linear independence after shifting by u^j. -/
def label (i : P.S) : P.ind.extend (Set.subset_univ P.S) :=
  ⟨i.val, P.ind.subset_extend (Set.subset_univ P.S) i.property⟩

def coefficient (i : P.S) : Exterior k I →ₗ[k] k :=
  (Module.Basis.extend P.ind).coord (P.label i)

theorem coefficient_self (i : P.S) : P.coefficient i i.val = 1 := by
  have e : (Module.Basis.extend P.ind) (P.label i) = i.val := Module.Basis.extend_apply_self _ _
  unfold coefficient
  rw [← e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem coefficient_ne {i j : P.S} (h : j ≠ i) : P.coefficient i j.val = 0 := by
  have e : (Module.Basis.extend P.ind) (P.label j) = j.val := Module.Basis.extend_apply_self _ _
  have ne : P.label i ≠ P.label j := by
    intro r
    have t := congrArg Subtype.val r.symm
    exact h (Subtype.ext t)
  unfold coefficient
  rw [← e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne ne]

theorem size_unit : P.size P.u = 0 := by
  have e := (evenLayers k I).project_slice 0 (b:=P.size P.u) (x:=P.u.val) (P.order P.u)
  have eo := (evenLayers k I).project_slice 0 (b:=0) (x:=P.u.val) (in_exact [])
  rw [if_pos rfl] at eo
  by_contra ne
  rw [if_neg ne, eo] at e
  exact one_ne e

theorem unit_grade : P.g P.u = -1 := by simp [g, P.size_unit]

end Palette
#print axioms Palette.choose
#print axioms Palette.weight
#print axioms Palette.unit_grade
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
