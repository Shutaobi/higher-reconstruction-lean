import HigherReconstruction.HHBarSmithMarkedRelations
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

/-! Actual right Taylor realization of the angular source in the deep case.
The only inputs here are the square of the initial angular operation
and, for comparison, named unmarked minimal-model uniqueness. -/
namespace Graph.SourceData
open Tail
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

theorem identities (sx : X.Square) : X.TailIdentity :=
  Tail.relations X.T X.right (X.valid sx).1 (X.valid sx).2.1 (X.valid sx).2.2

theorem explicit_model (sx : X.Square) (hx : Splits X.h b) (dx : Deep b)
    (d : Bool) :
    ∃ (c : (KoszulModel.Plain k I)ˣ)
      (L : KoszulModel.Minimal b d (X.weights d) (X.unfolded d)),
      KoszulModel.SmithPi.reduce k I c.val = 1 ∧
      c.val * squifferential X.T X.right = KoszulModel.smithD b * c.val ∧
      ∀ w : List (X.T.S × ℤ),
        KoszulModel.matrices k I (Unfold.forget (L.arrow.f w)) =
        koszulSign k (Unfold.cross d X.T.g w) •
          (c.val * phi X.T X.right (w.map Prod.fst) * (c⁻¹).val) := by
  exact X.adic_model sx hx dx (X.identities sx) d

theorem compare_direct (sx : X.Square) (sy : Y.Square) (hx : Splits X.h b)
    (hy : Splits Y.h b') (dx : Deep b) (dy : Deep b')
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) := by
  exact X.through_adic Y sx sy hx hy dx dy (X.identities sx) (Y.identities sy) z ku

end Graph.SourceData
#print axioms Graph.SourceData.identities
#print axioms Graph.SourceData.explicit_model
#print axioms Graph.SourceData.compare_direct
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
