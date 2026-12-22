import HigherReconstruction.HHBarAtOneSource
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

/-! Precise local external input: for a Smith superfiltered deformation
with this very disc and formal splitting, Ψ∘Φ lands in End(E₀).
Smith arXiv:1910.01096v3 §§2.3, 3.1–3.3: Lemma 3.3, Prop. 3.5, Prop. 3.9
(with Π a projection quasi-isomorphism); cf. Thm. 3, Remark 1.26.
No assumption on the critical locus and no extra marking. -/
namespace Graph
open KoszulModel (ToKoszul)

def LocalSmith (T : Palette k I) (h : MvPowerSeries I k) (b : I → MvPowerSeries I k) : Prop :=
  h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 → Splits h b →
  (∀ i, constantCoeff (b i) = 0) →
  ∀ μ : List T.S → Letters k T.S, μ [] = 0 → T.Super μ → T.Potential μ h →
    Nonempty (ToKoszul b T.g μ)

namespace SourceData
variable {b : I → MvPowerSeries I k} (X : SourceData k I)
  (u : ToKoszul b X.T.g X.right)

def localArrow (s : X.Square) (hb : Splits X.h b) (a : LocalSmith X.T X.h b) :
    ToKoszul b X.T.g X.right :=
  Classical.choice (a X.m_sq hb (X.compatible hb).1 X.right
    (X.valid s).1 (X.valid s).2.1 (X.valid s).2.2)

def leftPoint : KoszulModel.Point b X.T.g X.m where
  f := u.toSmithMap.f
  empty := u.toSmithMap.empty
  grade := u.toSmithMap.grade
  chain := (Smith.eq4 u.toSmithMap.grade).mp u.toSmithMap.eq4
  qi := u.quasi.asLeft

def directMinimal (s : X.Square) (d : Bool) :
    KoszulModel.Minimal b d (X.weights d) (X.unfolded d) where
  vanishes x := by
    simp [unfolded,Unfold.lift,m,X.N.minimal.zero]
  form := X.N.grade.form d
  squares := X.N.grade.square d s
  arrow := (X.leftPoint u).unfold X.N.grade d

theorem direct_projection (s : X.Square) (d : Bool) (w : List (X.T.S × ℤ)) :
    KoszulModel.matrices k I (Unfold.forget ((X.directMinimal u s d).arrow.f w)) =
      koszulSign k (Unfold.cross d X.T.g w) • u.F (w.map Prod.fst) := by
  change KoszulModel.matrices k I (Unfold.forget
    (Unfold.lift d X.T.g KoszulModel.g 0 u.toSmithMap.f w)) = _
  rw [Unfold.forget_lift,map_smul,u.coefficient]

end SourceData
end Graph

#print axioms Graph.LocalSmith
#print axioms Graph.SourceData.localArrow
#print axioms Graph.SourceData.directMinimal
#print axioms Graph.SourceData.direct_projection
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
