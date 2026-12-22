import HigherReconstruction.HHBarSmithChart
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

/-! Smith Definitions 1.7, 1.10: use the split presentation of Example 1.8.
Here the undeformed binary product is already exact (the potential begins
in degree three).  Higher corrections have suspended degree at most −1;
the parity condition then leaves only −1, −3, ... . -/
namespace Palette
variable (T : Palette k I)

theorem basic_axis (a : T.S) : T.basic (a,0) = a.val := by
  rw [T.basic_eq]
  exact one_smul (Periodic k) a.val

theorem times_first (a : T.S) : T.times T.u a = Finsupp.single a 1 := by
  change Unfold.forget (T.basic.repr (1 * a.val)) = _
  rw [one_mul,← T.basic_axis a,T.basic.repr_self,Unfold.forget_single]

theorem times_last (a : T.S) : T.times a T.u = Finsupp.single a 1 := by
  change Unfold.forget (T.basic.repr (a.val * 1)) = _
  rw [mul_one,← T.basic_axis a,T.basic.repr_self,Unfold.forget_single]

/-- Actual suffix-signed strict unit equations. -/
structure StrictRight (m : List T.S → Letters k T.S) : Prop where
  first : ∀ a, koszulSign k (T.g a + 1) • m [T.u,a] = Finsupp.single a 1
  last : ∀ a, m [a,T.u] = Finsupp.single a 1
  higher : ∀ w, w.length ≠ 2 → T.u ∈ w → m w = 0

theorem strict {m : List T.S → Letters k T.S} (hm : T.RightMinimal m)
    (h : ∀ w : List T.S, 3 ≤ w.length → T.u ∈ w → m w = 0) : T.StrictRight m where
  first a := (hm.pair _ _).trans (T.times_first a)
  last a := by
    have e := (hm.pair a T.u).trans (T.times_last a)
    rwa [T.unit_grade,neg_add_cancel,sign_zero,one_smul] at e
  higher w e i := by
    by_cases r : 3 ≤ w.length
    · exact h w r i
    match w with
    | [] => simp at i
    | [a] => exact hm.zero a
    | _::_::_ => simp only [List.length_cons] at r e; omega

structure Super (m : List T.S → Letters k T.S) : Prop where
  minimal : T.RightMinimal m
  grade : Unfold.Parity T.g T.g 1 m
  stasheff : Smith.Eq2 T.g m
  unit : T.StrictRight m
  lower : ∀ w : List T.S, 3 ≤ w.length → ∀ a ∈ (m w).support,
    T.g a ≤ degree T.g w - 1

theorem super_degree {m : List T.S → Letters k T.S} (s : T.Super m)
    (w : List T.S) (e : 3 ≤ w.length) (a : T.S) (ha : a ∈ (m w).support) :
    ∃ j : ℕ, T.g a = degree T.g w - 1 - 2*(j:ℤ) := by
  have b := s.lower w e a ha
  have d := s.grade w a ha
  unfold Int.ModEq at d
  exact ⟨((degree T.g w - 1 - T.g a) / 2).toNat,by omega⟩

theorem super_of_left {m : List T.S → Letters k T.S} (h : T.Minimal m)
    (p : Unfold.Parity T.g T.g 1 m)
    (sq : (insertionBar T.g m).comp (insertionBar T.g m) = 0)
    (unit : ∀ w : List T.S, 3 ≤ w.length → T.u ∈ w → m w = 0)
    (lower : ∀ w : List T.S, 3 ≤ w.length → ∀ a ∈ (m w).support,
      T.g a ≤ degree T.g w - 1) : T.Super (Smith.adjust T.g m) := by
  have s := (T.right_minimal m).mpr h
  exact ⟨s,Smith.adjusted p,(Smith.eq2 p).mpr sq,T.strict s
    (fun w e i => by rw [Smith.adjust,unit w e i,smul_zero]),
    fun w e a ha => lower w e a (Finsupp.support_smul ha)⟩

end Palette

#print axioms Palette.strict
#print axioms Palette.super_degree
#print axioms Palette.super_of_left
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
