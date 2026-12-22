import HigherReconstruction.HHBarCFSeries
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
/-! Cattaneo–Felder, Theorem A.4/Proposition A.5: the external input
is the polarized L∞ equation on scalar cubic monomial fields for the
specified family with its chosen edge convention. Input brackets are
zero here. No formal h, Maurer–Cartan output, square, quasi-isomorphism,
or equality with a geometric model is included in this input. -/
namespace Family
variable (D : Family K T)

def A4 : Prop :=
  letI := alphabet T
  CF.Polarized T.g D.symbol

def source (h : P k I) (c : h ∈ IsLocalRing.maximalIdeal (P k I)^3) : SourceData k I :=
  ⟨T,h,c,D.actual h,Star.first_normalized D.twist h (D.raw h)⟩

theorem square (e : D.A4) (h : P k I) :
    (insertionBar T.g (D.actual h).m).comp (insertionBar T.g (D.actual h).m) = 0 := by
  letI := alphabet T
  exact CF.square (p:=D.symbol) e (specialize h) (D.evaluation h) (D.actual h).grade

theorem squares (e : D.A4) (h : P k I) (d : Bool) :
    let a := lift d T.g T.g 1 (D.actual h).m
    let B := insertionBar (Unfold.wt d T.g) a
    B.comp B = 0 :=
  (D.actual h).grade.square d (D.square e h)

theorem graph_units (h : P k I) (d : Bool) :
    Unfold.Unital (Unfold.wt d T.g) (T.u,0) (lift d T.g T.g 1 (D.actual h).m) :=
  (D.actual h).unital.extend d

theorem discs {h : P k I} (c : h ∈ IsLocalRing.maximalIdeal (P k I)^3) :
    T.Potential (D.actual h).m (-h) ∧ T.Potential (Smith.adjust T.g (D.actual h).m) h :=
  Star.compute D.twist h (D.raw h) c

theorem geometric (e : D.A4) {h : P k I} {b : I → P k I}
    (c : h ∈ IsLocalRing.maximalIdeal (P k I)^3) (s : Splits h b) (u : Deep b) (d : Bool) :
    ∃ L : KoszulModel.Minimal b d (Unfold.wt d T.g) (lift d T.g T.g 1 (D.actual h).m),
      WithUnit (T.u,0) L :=
  (D.source h c).unital_model (D.square e h) s u d

end Family
end Graph.Angular
#print axioms Graph.Angular.Family.square
#print axioms Graph.Angular.Family.squares
#print axioms Graph.Angular.Family.graph_units
#print axioms Graph.Angular.Family.geometric
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
