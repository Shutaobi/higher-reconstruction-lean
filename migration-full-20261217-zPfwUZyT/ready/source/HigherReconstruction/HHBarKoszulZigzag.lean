import HigherReconstruction.HHBarKoszulSpec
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

/-! No common identification of periods is used. A strict unmarked
dg zigzag between the concrete models gives the required comparison
*only* through the named external minimal-model uniqueness theorem. -/
namespace Graph.Angular.Spec
universe z z'
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {K : Type z} {K' : Type z'} [Field K] [Field K']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : Spec k I K) (Y : Spec k I' K')
    (sx : X.Square) (sy : Y.Square) (cx : X.Classify) (cy : Y.Classify)
    (U : X.AtKoszul b) (V : Y.AtKoszul b') {d : Bool}
    (zpath : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d)

include sx sy cx cy U V zpath ku
theorem keller_of_zigzag : Nonempty (X.Keller Y d) :=
  ku (X.targetMinimal sx cx U d) (Y.targetMinimal sy cy V d) zpath

theorem quantified :
    ∃ F : Route (Unfold.wt d X.T.g) (Unfold.wt d Y.T.g)
      (X.unfolded d) (Y.unfolded d),
      (expand F.terms).comp (insertionBar (Unfold.wt d X.T.g) (X.unfolded d)) =
        (insertionBar (Unfold.wt d Y.T.g) (Y.unfolded d)).comp (expand F.terms) ∧
      Function.Bijective (unary F.terms) ∧
      ∃ E : X.Keller Y d, ∀ w, F.e w =
        ((Y.point sy cy).localRoute d).e.symm (E.e (expand ((X.point sx cx).arrow d) w)) := by
  obtain ⟨E⟩ := X.keller_of_zigzag Y sx sy cx cy U V zpath ku
  let F := (X.point sx cx).conjugate (Y.point sy cy) E
  exact ⟨F,F.array_chain,F.bijective,E,fun _ => rfl⟩

end Graph.Angular.Spec
#print axioms Graph.Angular.Spec.keller_of_zigzag
#print axioms Graph.Angular.Spec.quantified
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
