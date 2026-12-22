import HigherReconstruction.HHBarCharHyperVacant
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

variable (k : Type u) [Field k] (w : J → I)

def active (i : Leg I) : Prop :=
  ∀ j, c (P k I) (w j) (basis k I i) = 0

abbrev Selected := {i : Leg I // active k w i}
abbrev Vec := Selected k w → Target k I

instance slotFinite : Fintype (Selected k w) := by
  classical
  exact Fintype.ofFinite _

def read : Space k I →ₗ[Target k I] Vec k w where
  toFun z i := (basis k I).repr z i.val
  map_add' x y := by funext i;rw [map_add];rfl
  map_smul' a x := by funext i;rw [map_smul];rfl

open scoped Classical in
def pad : Vec k w →ₗ[Target k I] (Leg I → Target k I) where
  toFun z i := if h : active k w i then z ⟨i,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : active k w i <;> simp [h]
  map_smul' r x := by
    funext i
    by_cases h : active k w i <;> simp [h]

def inflate : Vec k w →ₗ[Target k I] Space k I :=
  (basis k I).equivFun.symm.toLinearMap.comp (pad k w)

theorem inflate_repr (x : Vec k w) (i : Leg I) :
    (basis k I).repr (inflate k w x) i = pad k w x i :=
  congrFun ((basis k I).equivFun.apply_symm_apply (pad k w x)) i

theorem read_inflate (x : Vec k w) : read k w (inflate k w x) = x := by
  funext i
  change (basis k I).repr (inflate k w x) i.val = _
  rw [inflate_repr]
  exact dif_pos i.property

theorem inflate_injective : Function.Injective (inflate k w) :=
  Function.LeftInverse.injective (read_inflate k w)

theorem inflate_grade {x : Vec k w} (n : ℤ) :
    inflate k w x ∈ vectors (basis k I) (len I) n ↔
    x ∈ vectors (Pi.basisFun (Target k I) (Selected k w)) (fun i => len I i.val) n := by
  constructor
  · intro h i
    have e : Mono (n + len I i.val) ((basis k I).repr (inflate k w x) i.val) := h i.val
    rw [inflate_repr] at e
    rw [Pi.basisFun_repr]
    rwa [show pad k w x i.val = x i from dif_pos i.property] at e
  · intro h i
    change Mono _ ((basis k I).repr (inflate k w x) i)
    rw [inflate_repr]
    by_cases e : active k w i
    · rw [show pad k w x i=x ⟨i,e⟩ from dif_pos e]
      have a := h ⟨i,e⟩
      rw [Pi.basisFun_repr] at a
      exact a
    · rw [show pad k w x i=0 from dif_neg e]
      exact Mono.zero _

theorem read_grade {x : Space k I} (n : ℤ) (h : x ∈ vectors (basis k I) (len I) n) :
    read k w x ∈ vectors (Pi.basisFun (Target k I) (Selected k w)) (fun i => len I i.val) n := by
  intro i
  rw [Pi.basisFun_repr]
  exact h i.val

#print axioms read_inflate
#print axioms inflate_grade


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
