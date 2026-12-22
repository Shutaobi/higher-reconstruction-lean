import HigherReconstruction.HHBarCharHyperUnits
import Mathlib.Data.Finset.NoncommProd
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

structure Blocks (T : Finset I) (b : I → P k I) (y w : J → I) : Prop where
  off : ∀ j, w j ∉ T
  apart : ∀ i j, y i ≠ w j
  inj : Function.Injective w
  col : ∀ i, b (y i) = X (w i)
  zero : ∀ i, b (w i) = 0

theorem chooser12 (k : Type*) [Field k] (i : Bool)
    (h : a ≠ t) (e : s ≠ r) (d : t ≠ r) :
    Commute (chooseE k i a r) (e₁₂ k s t) := by
  have A := anti12_12 (k:=k) h e
  have B := (anti12_21 (k:=k) s d.symm).sym
  cases i
  · exact A.product B
  · exact B.product A

theorem chooser21 (k : Type*) [Field k] (i : Bool) (a : I) (d : t ≠ r) :
    Commute (chooseE k i a r) (e₂₁ k t) := by
  have A := anti12_21 (k:=k) a d
  have B := anti21_21 k r t
  cases i
  · exact A.product B
  · exact B.product A

theorem chooser (k : Type*) [Field k] (i j : Bool)
    (h : a ≠ t) (e : s ≠ r) (d : t ≠ r) :
    Commute (chooseE k i a r) (chooseE k j s t) := by
  have A := chooser12 k i h e d
  have B := chooser21 k i a d
  cases j
  · exact A.mul_right B
  · exact B.mul_right A

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

include B in
theorem commute (s t : J → Bool) {i j : J} (h : i ≠ j) :
    Commute (chooseE k (s i) (y i) (w i)) (chooseE k (t j) (y j) (w j)) :=
  chooser k _ _ (B.apart i j) (B.apart j i) (B.inj.ne h.symm)

def cut (s : J → Bool) (S : Finset J) : ordinary k I :=
  S.noncommProd (fun i => chooseE k (s i) (y i) (w i))
    (fun _ _ _ _ h => B.commute s s h)

theorem empty (s : J → Bool) : B.cut s ∅ = 1 := Finset.noncommProd_empty _ _

theorem cut_insert [DecidableEq J] (s : J → Bool) {i : J} {S : Finset J} (h : i ∉ S) :
    B.cut s (insert i S) = chooseE k (s i) (y i) (w i) * B.cut s S :=
  Finset.noncommProd_insert_of_notMem S i _ _ h

theorem take_left [DecidableEq J] (s : J → Bool) {S : Finset J} (i : J) (h : i ∈ S) :
    B.cut s S = chooseE k (s i) (y i) (w i) * B.cut s (S.erase i) :=
  (Finset.mul_noncommProd_erase S h _ _).symm

theorem take_right [DecidableEq J] (s : J → Bool) {S : Finset J} (i : J) (h : i ∈ S) :
    B.cut s S = B.cut s (S.erase i) * chooseE k (s i) (y i) (w i) :=
  (Finset.noncommProd_erase_mul S h _ _).symm

def project [Fintype J] (s : J → Bool) := B.cut s Finset.univ

#print axioms cut
#print axioms take_left
#print axioms take_right
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
