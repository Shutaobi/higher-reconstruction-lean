import HigherReconstruction.HHBarCharHExtTotal
import HigherReconstruction.HHBarCharHExtOddRank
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

namespace Intrinsic
variable {B C : DiagonalDGA.Algebra.{u,v} k}
    {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]

/-- A presentation whose two numerical invariants have been *computed*
without marking a Laurent period. -/
structure Classified (B : DiagonalDGA.Algebra.{u,v} k) (X : Type*) [Ring X] [Module k X]
    (l : ℕ) (ε : Bool) extends Form B X where
  N : Submodule k X
  nil : ∀ x, x ∈ N ↔ x ∈ grade 1 ∧ IsNilpotent x
  dim : Module.finrank k (Tangent N) = l
  unit : ε=true ↔ ∃ x : X, x ∈ grade 1 ∧ IsUnit x

namespace Classified
open PointRecovery.Morita
variable {l m : ℕ} {ε η : Bool}
    (P : Classified B X l ε) (Q : Classified C Y m η)
include P Q

theorem compareH (t : HEquiv B C) : l=m ∧ ε=η := by
  have f := P.toForm.tangent Q.toForm t P.N Q.N P.nil Q.nil
  have h : ε=true ↔ η=true :=
    P.unit.trans ((P.toForm.oddUnit Q.toForm t).trans Q.unit.symm)
  exact ⟨P.dim.symm.trans (f.finrank_eq.trans Q.dim),by cases ε <;> cases η <;> simp_all⟩

theorem compare (z : Zigzag B C) : l=m ∧ ε=η := by
  obtain ⟨t⟩ := HEquiv.ofZigzag z
  exact P.compareH Q t

#print axioms compare
end Classified
end Intrinsic

open Intrinsic Axis.Residual

namespace Deep
variable (d : Deep b)

def evenClass : Classified (ordinaryAlgebra b) (Exterior k I) (Fintype.card I) false where
  grade := piece k I
  direct := internal
  read := d.even
  one := d.even_one
  mul := d.even_mul
  N := piece k I 1
  nil x := ⟨fun h => ⟨h,(wedge_nil_iff x).mpr (odd_aug h (by decide))⟩,fun h => h.1⟩
  dim := even_rank
  unit := by
    constructor
    · intro e;cases e
    · rintro ⟨x,hx,ex⟩
      exact (wedge_odd_no hx (by decide) ex).elim

def oddClass : Classified (Square.algebra b) (Clifford k I) (Fintype.card I) true where
  grade := Clifford.grade k I
  direct := Clifford.internal
  read n := (d.odd n).trans (Clifford.presentation k I n)
  one := d.odd_one
  mul := d.odd_mul
  N := Clifford.N1 k I
  nil _ := Clifford.N1_iff
  dim := Clifford.odd_rank
  unit := ⟨fun _ => ⟨Clifford.Q k I,Clifford.Q_grade,Clifford.unit⟩,fun _ => rfl⟩

#print axioms evenClass
#print axioms oddClass
end Deep
end HExt
end HigherReconstruction.Characteristic.K
