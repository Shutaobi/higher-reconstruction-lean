import HigherReconstruction.DiagonalBRTVRoof
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace Concrete
open Family
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    {u v : End k I} {S : Finset I} (h : S ⊆ T)
    {a d : k → ordinary k I}
set_option maxRecDepth 4500




variable (ad : Adapted T b)
    (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u)
local notation "N" => (deform ad hu gu)
local notation "P₀" => (PointRecovery.point hb)
local notation "Kₜ" => (Differential.object (Differential.changed hb N t))
local notation "φ" => (algebraMap k (R k I))
local notation "𝒞" => (framed φ (Cones.Thick φ P₀))


open DiagonalBar.Prism

/-- Lemma 2.4 with both actual generators, mixed Hom comparison
over the polynomial line and all its fibers, and actual evaluation
at each fiber. No relative Morita or detection hypothesis. -/
theorem lemma24 :
    (∀ t : k, Cones.Thick φ P₀ =
      Cones.Thick φ (Differential.changed hb N t).object) ∧
    (∀ x, (𝒞).dg.Hull ((leftIn hb ad).obj ()) x) ∧
    (∀ (t : k) x, (𝒞).dg.Hull ((rightIn hb t ad hu gu).obj ()) x) ∧
    (∀ i j : Bool, Quasi ((N).includeP i j)) ∧
    (∀ s t : k, Quasi ((N).inclusion s t)) ∧
    ∀ (p : ℤ) (x : (source ad).bar.HH p), ∃ z : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p,
      Extends z x ∧ ∀ t : k,
        (source ad).bar.cls p (fiber z false t) = x ∧
        DiagonalClasses.cls ((N).full t t) (p+1)
          (atMatrix N ad t ((source ad).bar.empty p (fiber z true t))) =
        atTwist N ad t p ((source ad).bar.chi p (changeBy ad hu gu x t)) := by
  exact ⟨fun r => twist_thick hb r ad hu gu, (roof hb 0 ad hu gu).2.2.1,
    fun r => (roof hb r ad hu gu).2.2.2, (Family.lemma24Internal ad hu gu).2⟩

#print axioms lemma24
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
