import HigherReconstruction.HHBarCFActual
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

namespace Graph.Angular
universe z δ
variable {K : Type z} [Field K] {T : Palette k I} {j : ℕ}
open scoped Classical
/-! Return to the earlier Spec interface with the *actual* canonical
target on the same exterior alphabet. No input from classification. -/
namespace Family
variable (D : Family K T) (h : P k I) (c : h ∈ IsLocalRing.maximalIdeal (P k I)^3)

def spec (h : P k I) (c : h ∈ IsLocalRing.maximalIdeal (P k I)^3) : Spec k I K where
  T := T
  S := T
  h := h
  cubic := c
  twist := D.twist
  terms := D.angular h
  r := Smith.adjust T.g (D.actual h).m
  binary := (T.right_minimal _).mpr (D.actual h).minimal
  grade := Smith.adjusted (D.actual h).grade

theorem rolled (d : Bool) :
    (D.spec h c).rolled d = (D.spec h c).unfolded d := by
  have e (f : List T.S → Letters k T.S) : Smith.adjust T.g (Smith.adjust T.g f) = f := by
    funext w
    rw [Smith.adjust,Smith.adjust,sign_smul_involutive]
  exact congrArg (Unfold.lift d T.g T.g 1) (e (D.actual h).m)

theorem source_eq : (D.spec h c).source = D.source h c := rfl

theorem angular_square (e : D.A4) : (D.spec h c).Square := D.square e h

theorem atOne (e : D.A4) {b : I → P k I} (s : Splits h b) (u : Deep b) :
    Nonempty ((D.spec h c).AtOne b) := by
  let X := D.source h c
  have sq : X.Square := D.square e h
  obtain ⟨_,a,_,_⟩ := Tail.Relations.at_Koszul (X.valid sq).2.1 (X.identities sq) s u
  exact ⟨s,a⟩

theorem atKoszul (e : D.A4) {b : I → P k I} (s : Splits h b) (u : Deep b) :
    Nonempty ((D.spec h c).AtKoszul b) :=
  (D.atOne h c e s u).map Spec.AtOne.toAtKoszul

end Family
end Graph.Angular
#print axioms Graph.Angular.Family.rolled
#print axioms Graph.Angular.Family.angular_square
#print axioms Graph.Angular.Family.atKoszul
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
