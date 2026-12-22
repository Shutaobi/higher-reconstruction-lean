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
namespace Family
universe z'
variable {I' : Type v} [Fintype I'] [DecidableEq I'] {K' : Type z'} [Field K']
    {T' : Palette k I'} (D : Family K T) (D' : Family K' T')
    {h : P k I} {h' : P k I'} {b : I → P k I} {b' : I' → P k I'}
    (e : D.A4) (e' : D'.A4)
    (hc : h ∈ IsLocalRing.maximalIdeal (P k I)^3) (hc' : h' ∈ IsLocalRing.maximalIdeal (P k I')^3)
    (s : Splits h b) (s' : Splits h' b') (u : Deep b) (u' : Deep b')
include e e' hc hc' s s' u u'
/-! End-to-end unmarked comparison before applying the homogeneous
linear part. The operation on each side is exactly the unfolded CF
network, with the full signed crossing rule supplied by Unfold.lift. -/
theorem unmarked {d : Bool}
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : UnitalUniqueness k I I' d) :
    Nonempty ((D.source h hc).UnitalComparison (D'.source h' hc') d) :=
  (D.source h hc).compare_unital (D'.source h' hc')
    (D.square e h) (D'.square e' h') s s' u u' z ku

theorem even_input
    (z : PointRecovery.Morita.Zigzag (HExt.model b false) (HExt.model b' false))
    (ku : UnitalUniqueness k I I' false) :
    ∃ F : List (T.S × ℤ) → Letters k (T'.S × ℤ),
      Taylor.Input T.evenFrame T'.evenFrame F
        (lift false T.g T.g 1 (D.actual h).m)
        (lift false T'.g T'.g 1 (D'.actual h').m) ∧
      HigherReconstruction.HHBarMap.Strict (T.u,0) (T'.u,0) F := by
  obtain ⟨q⟩ := D.unmarked D' e e' hc hc' s s' u u' z ku
  exact ⟨q.arrow.terms,(D.source h hc).even_input (D'.source h' hc') q.arrow,q.strict⟩

theorem odd_input
    (z : PointRecovery.Morita.Zigzag (HExt.model b true) (HExt.model b' true))
    (ku : UnitalUniqueness k I I' true) :
    ∃ F : List (T.S × ℤ) → Letters k (T'.S × ℤ),
      Taylor.Input T.oddFrame T'.oddFrame F
        (lift true T.g T.g 1 (D.actual h).m)
        (lift true T'.g T'.g 1 (D'.actual h').m) ∧
      HigherReconstruction.HHBarMap.Strict (T.u,0) (T'.u,0) F := by
  obtain ⟨q⟩ := D.unmarked D' e e' hc hc' s s' u u' z ku
  exact ⟨q.arrow.terms,(D.source h hc).odd_input (D'.source h' hc') q.arrow,q.strict⟩

end Family
end Graph.Angular
#print axioms Graph.Angular.Family.unmarked
#print axioms Graph.Angular.Family.even_input
#print axioms Graph.Angular.Family.odd_input
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
