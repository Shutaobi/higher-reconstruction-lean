import HigherReconstruction.HHBarCharResidualFields
import HigherReconstruction.HHBarCharHyperPair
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

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

/-- Eliminate i by the odd field multiplying Xᵢ in D. For a pair
y·w in the manuscript the only nonzero correction is g w = some y;
the square branch instead has g t = some t. -/
def jet (k : Type*) [Field k] (o : Option I) : I → Target k I :=
  match o with
  | none => 0
  | some j => uPow k I 1 • e (P k I) j

def letter (k : Type*) [Field k] (g : I → Option I) (i : I) : ordinary k I :=
  factorization (LinearMap.proj i) (jet k (g i))

abbrev adj (k : Type*) [Field k] (g : I → Option I) (i : I) :=
  delta (letter k g i)

theorem bare (k : Type*) [Field k] (h : g i = none) :
    letter k g i = c (P k I) i := by
  rw [letter,h,jet,factorization,map_zero,add_zero]

theorem shifted (k : Type*) [Field k] (h : g i = some a) :
    letter k g i = c (P k I) i + uPow k I 1 • rise k a := by
  rw [letter,h,jet,factorization,map_smul]

theorem letter_wt (k : Type*) [Field k] (g : I → Option I) (i : I) :
    wt 1 (letter k g i) := by
  cases h : g i with
  | none => rw [bare k h];exact c_wt i
  | some j =>
    rw [shifted k h]
    exact (c_wt i).add (degree.scalar
      (Mono.single _ _ (show (2:ℤ)*1=2 by rfl)) (axis_grade j))

theorem adj_wt (g : I → Option I) (i : I) (hx : wt n x) :
    wt (n+1) (adj k g i x) :=
  mixed_wt _ _ (letter_wt k g i) (letter_wt k g i) n x hx

theorem adj_rise (g : I → Option I) (i j : I) (x : ordinary k I) :
    adj k g i (rise k j * x) = (if i=j then x else 0) - rise k j * adj k g i x := by
  rw [adj,rise,letter,Car.remove,LinearMap.proj_apply,e]
  by_cases h : i=j
  · subst j; simp
  · rw [Pi.single_eq_of_ne h,zero_smul,if_neg h]

theorem wipe_letter (g : I → Option I) (i j : I) :
    wipe k i (letter k g j) = letter k g j := by
  cases h : g j with
  | none => rw [bare k h];exact change_take (eraseL k i) j
  | some l =>
    rw [shifted k h,map_add,show wipe k i (c (P k I) j) = c (P k I) j from change_take _ _]
    have e : eraseL k i (uPow k I 1) = uPow k I 1 := by
      rw [uPow,eraseL_single,map_one]
    rw [wipe,change_smul,e,show changeRing I (eraseL k i) (rise k l) = rise k l from wipe_rise _ _]

theorem wipe_adj (g : I → Option I) (i j : I) (x : ordinary k I) :
    wipe k i (adj k g j x) = adj k g j (wipe k i x) := by
  rw [adj,delta_apply,map_sub,map_mul,map_mul,wipe_letter,delta_apply,
      show wipe k i (parity x) = parity (wipe k i x) from change_parity _ _]

#print axioms adj_wt
#print axioms adj_rise
#print axioms wipe_adj


end Residual
end Axis
end HigherReconstruction.Characteristic.K
