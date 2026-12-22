import HigherReconstruction.HHBarSmithSourceRelations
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

/-! Unmarked consequence for the actual models in §3.1, with only
the two specialized identities of Smith §3.1 left as local inputs. -/
namespace Graph.SourceData
open Tail
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

abbrev TailIdentity := Relations X.T X.h X.right

theorem adic_model (sx : X.Square) (hx : Splits X.h b) (dx : Deep b) (x : X.TailIdentity)
    (d : Bool) :
    ∃ (c : (KoszulModel.Plain k I)ˣ)
      (L : KoszulModel.Minimal b d (X.weights d) (X.unfolded d)),
      KoszulModel.SmithPi.reduce k I c.val = 1 ∧
      c.val * squifferential X.T X.right = KoszulModel.smithD b * c.val ∧
      ∀ w : List (X.T.S × ℤ),
        KoszulModel.matrices k I (Unfold.forget (L.arrow.f w)) =
        koszulSign k (Unfold.cross d X.T.g w) •
          (c.val * phi X.T X.right (w.map Prod.fst) * (c⁻¹).val) := by
  obtain ⟨u,a,e,z⟩ := Relations.at_Koszul (X.valid sx).2.1 x hx dx
  refine ⟨u.c,X.directMinimal a sx d,e,u.intertwine,?_⟩
  intro w
  rw [X.direct_projection,z]

theorem through_adic (sx : X.Square) (sy : Y.Square) (hx : Splits X.h b)
    (hy : Splits Y.h b') (dx : Deep b) (dy : Deep b')
    (x : X.TailIdentity) (y : Y.TailIdentity)
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) := by
  obtain ⟨_,a,_,_⟩ := Relations.at_Koszul (X.valid sx).2.1 x hx dx
  obtain ⟨_,a',_,_⟩ := Relations.at_Koszul (Y.valid sy).2.1 y hy dy
  exact X.through_matrices Y sx sy a a' z ku

end Graph.SourceData
#print axioms Graph.SourceData.adic_model
#print axioms Graph.SourceData.through_adic
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
