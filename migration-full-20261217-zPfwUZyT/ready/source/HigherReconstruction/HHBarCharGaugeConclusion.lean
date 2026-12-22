import HigherReconstruction.HHBarCharGaugeAction
import HigherReconstruction.HHBarCharGaugeMatrix

/-! §2.4's specialization formula without a Morita input.
The roof is β : Bᵗ → Mᵗ, z : Bᵗ → Mᵗ[p+1]; action = z ∘ section.
The theorem is about actual classes of matrices at EVERY scalar t;
it is not a blanket base-change theorem for Hochschild cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

namespace Family
variable [CharZero k] {u : End k I}
variable (ad : Adapted T b) (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u)
set_option maxHeartbeats 1500000
local notation "Mₜ" => (deform ad hu gu)
open DiagonalBar.Gauge

theorem direct24 :
    ∃ G : GaugeData ad hu gu, ∀ t : k,
      DiagonalTower.Quasi (projection (twistOdd ad hu gu) t) ∧
      (∀ n a, (projection (twistOdd ad hu gu) t).app n
        ((G.lift t).sectionChain.app n a) = a) ∧
      ∀ (p : ℤ) (z : (source ad).bar.cycles p),
        (∀ a b, (G.lift t).action z ((source ad).mul a b) =
          (source ad).mul ((G.lift t).action z a) b) ∧
        (∀ a, twisted (twistOdd ad hu gu) t ((G.lift t).action z a) =
          koszulSign k (p+1) • (G.lift t).action z (twisted (twistOdd ad hu gu) t a)) ∧
        ∃ v : DiagonalClasses.cycles ((Mₜ).full t t) (p+1),
          v.val.val = decode k T ((G.lift t).action z (frame ad).unit.e) ∧
          DiagonalClasses.cls ((Mₜ).full t t) (p+1) v =
            atTwist Mₜ ad t p ((source ad).bar.chi p
              (changeBy ad hu gu ((source ad).bar.cls p z) t)) := by
  obtain ⟨G⟩ := gauge_exists ad hu gu
  refine ⟨G,fun t => ⟨projection_quasi _ _ (frame ad).unit,(G.lift t).split_chain,?_⟩⟩
  intro p z
  refine ⟨(G.lift t).action_right z,(G.lift t).action_chain z,?_⟩
  rw [(G.lift t).action_unit z]
  exact G.matrix z t

#print axioms direct24
#check direct24
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
