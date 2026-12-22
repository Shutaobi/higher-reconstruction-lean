import HigherReconstruction.HHBarSmithStrictAdic
import HigherReconstruction.HHBarSmithMarkedGraph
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

/-! The angular source is itself a minimal model via a strictly unital
arrow. No auxiliary target palette, Smith classification or prescribed
period action is needed. -/
namespace Graph.SourceData
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

theorem unital_model (sx : X.Square) (hx : Splits X.h b) (dx : Deep b) (d : Bool) :
    ∃ L : KoszulModel.Minimal b d (X.weights d) (X.unfolded d), WithUnit (X.T.u,0) L :=
  X.strict_model sx hx dx (X.identities sx) d

theorem compare_unital (sx : X.Square) (sy : Y.Square)
    (hx : Splits X.h b) (hy : Splits Y.h b') (dx : Deep b) (dy : Deep b')
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : UnitalUniqueness k I I' d) :
    Nonempty (X.UnitalComparison Y d) :=
  X.strict_adic Y sx sy hx hy dx dy (X.identities sx) (Y.identities sy) z ku

theorem comparison_word (c : X.UnitalComparison Y d) :
    HigherReconstruction.HHBarMap.Strict (X.T.u,0) (Y.T.u,0) c.arrow.terms ∧
    (expand c.arrow.terms).comp (insertionBar (X.weights d) (X.unfolded d)) =
      (insertionBar (Y.weights d) (Y.unfolded d)).comp (expand c.arrow.terms) ∧
    Function.Bijective (expand c.arrow.terms) :=
  ⟨c.strict,c.arrow.array_chain,by rw [c.arrow.expansion]; exact c.arrow.e.bijective⟩

end Graph.SourceData
#print axioms Graph.SourceData.unital_model
#print axioms Graph.SourceData.compare_unital
#print axioms Graph.SourceData.comparison_word
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
