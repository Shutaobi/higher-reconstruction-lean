import HigherReconstruction.HHBarSmithPiTwo
import HigherReconstruction.HHBarAtOneComparison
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

/-! Named local input in Smith's right conventions, arXiv:1910.01096v3,
§§2.3 and 3.1–3.3, esp. Lemma 3.3, Propositions 3.5 and 3.9 (19).
Ψ∘Φ and the projected leading map on the vacuum are the outside data;
neither quasi-isomorphism is a premise. -/
namespace Graph
open KoszulModel (Direct firstMatrix)
open KoszulModel.SmithPi (project ofTriangle)

def ProjectedSmith (T : Palette k I) (h : MvPowerSeries I k) (b : I → MvPowerSeries I k) :
    Prop :=
  h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 → Splits h b →
  (∀ i, constantCoeff (b i) = 0) →
  ∀ μ : List T.S → Letters k T.S, μ [] = 0 → T.Super μ → T.Potential μ h →
    ∃ u : Direct b T.g μ, Function.Bijective ((project k I).comp (firstMatrix u.F))

theorem ProjectedSmith.localSmith {T : Palette k I} {h : MvPowerSeries I k}
    {b : I → MvPowerSeries I k} (s : ProjectedSmith T h b) : LocalSmith T h b := by
  intro hm hb hc μ z f p
  obtain ⟨u,t⟩ := s hm hb hc μ z f p
  exact ⟨ofTriangle hc u f.minimal.zero t⟩

namespace SourceData
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

theorem through_projection (sx : X.Square) (sy : Y.Square) (hx : Splits X.h b)
    (hy : Splits Y.h b') (x : ProjectedSmith X.T X.h b) (y : ProjectedSmith Y.T Y.h b')
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) :=
  X.through_smith Y sx sy hx hy x.localSmith y.localSmith z ku

end SourceData
end Graph

#print axioms Graph.ProjectedSmith
#print axioms Graph.ProjectedSmith.localSmith
#print axioms Graph.SourceData.through_projection
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
