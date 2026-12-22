import HigherReconstruction.HHBarAngularSource
import HigherReconstruction.HHBarRouteNormal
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

/-! Independent charts and independent analytic fields. The comparison
in the middle depends only on the specified targets; there is no hidden
compatibility with any locally chosen isomorphism or marking. -/
namespace Graph.Angular.Spec
open Taylor
universe z z'
variable [Fintype J] [DecidableEq J] {K : Type z} {K' : Type z'} [Field K] [Field K']
    (X : Spec k I K) (Y : Spec k J K')

abbrev Keller (d : Bool) :=
  Route (Unfold.wt d X.S.g) (Unfold.wt d Y.S.g) (X.rolled d) (Y.rolled d)

variable (x : X.Square) (y : Y.Square) (a : X.Classify) (b : Y.Classify)
include x y a b

theorem unmarked {d : Bool} (E : X.Keller Y d) :
    let M := X.point x a
    let N := Y.point y b
    let F := M.cmp N E
    (expand F).comp (insertionBar (Unfold.wt d X.T.g) (X.unfolded d)) =
      (insertionBar (Unfold.wt d Y.T.g) (Y.unfolded d)).comp (expand F) ∧
    ∀ w, expand F w = (N.localRoute d).e.symm (E.e (expand (M.arrow d) w)) :=
  ⟨(X.point x a).c_conjugate (Y.point y b) E,(X.point x a).c_expands (Y.point y b) E⟩

theorem adjusted_even (E : X.Keller Y false) :
    let M := X.point x a
    let N := Y.point y b
    let A := M.evenInput N E
    let L := A.even.toStrict
    let T := X.T.evenFrame
    let S := Y.T.evenFrame
    let f := adjusted T S (M.cmp N E) L
    let t := Taylor.transfer (Taylor.linear T S L) (Y.unfolded false)
    let d := M.coeff N E 1
    d ≠ 0 ∧ IsNilpotent (A.f₁.e (U k I) - d • U k J) ∧
    L.e.symm (U k J) = d⁻¹ • U k I ∧
    (∀ v, L.e.symm (sectionOne v) = sectionOne ((evenGL L).symm v)) ∧
    Taylor.Input T T f (X.unfolded false) t ∧
    (insertionBar T.g t).comp (insertionBar T.g t) = 0 ∧ Function.Bijective (expand f) ∧
    (∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j) :=
  (X.point x a).normalize_even (Y.point y b) E

open Clifford

theorem adjusted_odd (E : X.Keller Y true) :
    let M := X.point x a
    let N := Y.point y b
    let A := M.oddInput N E
    let L := A.odd.toStrict
    let T := X.T.oddFrame
    let S := Y.T.oddFrame
    let f := adjusted T S (M.cmp N E) L
    let t := Taylor.transfer (Taylor.linear T S L) (Y.unfolded true)
    let d := M.coeff N E 1
    d ≠ 0 ∧ M.coeff N E 2 = d^2 ∧
    IsNilpotent (A.f₁.e (Q k I) - d • Q k J) ∧
    IsNilpotent (A.f₁.e (base (U k I)) - d^2 • base (U k J)) ∧
    L.e.symm (Q k J) = d⁻¹ • Q k I ∧
    L.e.symm (base (U k J)) = (d⁻¹)^2 • base (U k I) ∧
    (∀ v, L.e.symm (base (sectionOne v)) = base (sectionOne ((oddGL L).symm v))) ∧
    Taylor.Input T T f (X.unfolded true) t ∧
    (insertionBar T.g t).comp (insertionBar T.g t) = 0 ∧ Function.Bijective (expand f) ∧
    (∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j) :=
  (X.point x a).normalize_odd (Y.point y b) E

end Graph.Angular.Spec
#print axioms Graph.Angular.Spec.unmarked
#print axioms Graph.Angular.Spec.adjusted_even
#print axioms Graph.Angular.Spec.adjusted_odd
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
