import HigherReconstruction.HHBarDiscSupport
import Mathlib.LinearAlgebra.Alternating.Basic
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

/-! The differential-form part of the missed-external-vertex argument.
At each point an n-form pulled back from the configuration chart with
one external marking forgotten vanishes. Keep the integration field
distinct from the field carrying the exterior algebra. -/

namespace Graph.Angular
universe z
variable {K : Type z} [Field K] {n : ℕ}

abbrev Tangent (K : Type z) (n : ℕ) := Fin n → K
abbrev Alt (K : Type z) [Field K] (n m : ℕ) :=
  AlternatingMap K (Tangent K m) K (Fin n)

/-- Pointwise pullback along a projection dropping one coordinate. -/
def Descends (ω : Alt K n n) : Prop :=
  ∃ (τ : Alt K n (n-1)) (D : Tangent K n →ₗ[K] Tangent K (n-1)),
    ∀ v, ω v = τ (fun i => D (v i))

theorem top_vanish (hn : 0 < n) (ω : Alt K n n) (h : Descends ω) : ω = 0 := by
  obtain ⟨τ,D,e⟩ := h
  apply AlternatingMap.ext
  intro v
  rw [e,AlternatingMap.zero_apply]
  apply AlternatingMap.map_linearDependent
  intro r
  have b := r.fintype_card_le_finrank
  simp only [Tangent,Module.finrank_pi,Fintype.card_fin] at b
  omega

theorem dimension_positive (P : Smith.Profile I) : 0 < P.valence.sum := by
  have e := Smith.valence_lower P.valence P.cubic
  have n := P.active
  omega

end Graph.Angular
#print axioms Graph.Angular.top_vanish
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
