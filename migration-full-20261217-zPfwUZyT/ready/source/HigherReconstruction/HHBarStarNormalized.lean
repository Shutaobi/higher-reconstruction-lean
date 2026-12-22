import HigherReconstruction.HHBarStarCollection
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

/-! Quantization expressed by its first Taylor operator in full and a
free collection of scalar-vertex higher graphs, arity by arity. -/

namespace Graph.Star
variable {T S : Palette k I} (C : Twists T) (h : MvPowerSeries I k)
    (H : Network T) {r : List S.S → Letters k S.S}

/-- Keep every multi-vertex graph, regardless of how its weight is computed.
No hypotheses on any of their values on generators. -/
def rest (G : List (Summand T)) := G.filter (fun J => J.shape.valence.length != 1)

theorem no_single (G : List (Summand T)) : singles (rest G) = [] := by
  induction G with
  | nil => rfl
  | cons J G ih =>
    unfold singles rest at *
    by_cases e : J.shape.valence.length = 1
    · simp [e,ih]
    · simp [e,ih]

def network : Network T where
  terms n := if hn : 3 ≤ n then nodes T C h hn ++ rest (H.terms n) else []

theorem first_normalized : (network C h H).HKR₁ h := by
  intro v e
  simp only [network]
  rw [dif_pos e]
  have app (A B : List (Summand T)) : singles (A++B) = singles A ++ singles B :=
    List.filter_append A B
  rw [app,only,no_single,List.append_nil]
  exact nodes_gens T C h e v

theorem compute (c : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3) :
    T.Potential (network C h H).m (-h) ∧
      T.Potential (Smith.adjust T.g (network C h H).m) h :=
  (network C h H).potentials c (first_normalized C h H)

theorem comparison (c : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3)
    (sq : (insertionBar T.g (network C h H).m).comp
      (insertionBar T.g (network C h H).m) = 0)
    (B : S.RightMinimal r) (D : Unfold.Parity S.g S.g 1 r)
    (smith : T.Classification S r h) :
    ∃ f : Palette.Local T S (Smith.adjust T.g (network C h H).m) r,
      let M := Palette.localNode ((network C h H).super sq) B D f
      M.even.f₁.e (U k I) = U k I ∧ M.odd.f₁.e (Clifford.Q k I) = Clifford.Q k I :=
  (network C h H).local_equivalence c (first_normalized C h H) sq B D smith

end Graph.Star
#print axioms Graph.Star.first_normalized
#print axioms Graph.Star.compute
#print axioms Graph.Star.comparison
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
