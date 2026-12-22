import HigherReconstruction.HHBarDiscNetwork
import HigherReconstruction.HHBarDiscGenerator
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

/-! Removing all multi-vertex terms *before* passing to the disc sum.
For a word of degree-one generators the output size is 2−2b. -/

namespace Graph
variable {T : Palette k I}

theorem generators (T : Palette k I) (v : List I) :
    degree T.g (v.map T.gen) = 0 := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change T.g (T.gen i) + degree T.g (v.map T.gen) = 0
    rw [T.gen_degree,ih,add_zero]

namespace Summand
variable (G : Summand T)

theorem repeated_size (v : List I) {a : T.S}
    (e : a ∈ (G.eval (v.map T.gen)).support) :
    (T.size a:ℤ) = 2-2*(G.shape.valence.length:ℤ) := by
  have u := (G.support e).2
  rw [generators,Palette.g] at u
  omega

theorem repeated (v : List I) (r : G.shape.valence.length ≠ 1) :
    G.eval (v.map T.gen) = 0 := by
  apply Finsupp.ext
  intro a
  change G.eval (v.map T.gen) a = 0
  by_contra e
  have m := G.repeated_size v (Finsupp.mem_support_iff.mpr e)
  have t := G.shape.active
  omega

end Summand

def singles (G : List (Summand T)) := G.filter fun J => J.shape.valence.length == 1

theorem first_only (G : List (Summand T)) (v : List I) :
    correction G (v.map T.gen) = correction (singles G) (v.map T.gen) := by
  induction G with
  | nil => rfl
  | cons J G ih =>
    change J.eval _ + correction G _ = _
    rw [ih]
    unfold singles
    rw [List.filter_cons]
    by_cases h : J.shape.valence.length = 1
    · simp only [if_pos (beq_iff_eq.mpr h),correction,List.map_cons,List.sum_cons]
    · rw [if_neg (mt beq_iff_eq.mp h),J.repeated v h,zero_add]

theorem only_at (N : Network T) (v : List I) (h : 3 ≤ v.length) :
    N.m (v.map T.gen) = correction (singles (N.terms v.length)) (v.map T.gen) := by
  rw [N.higher (by simpa only [List.length_map] using h), List.length_map,first_only]

end Graph

#print axioms Graph.Summand.repeated_size
#print axioms Graph.first_only
#print axioms Graph.only_at
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
