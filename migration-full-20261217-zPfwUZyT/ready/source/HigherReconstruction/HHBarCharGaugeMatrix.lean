import HigherReconstruction.HHBarCharGaugeBuild
import HigherReconstruction.HHBarCharGaugeSpecialize
import HigherReconstruction.HHBarCharGaugeCoevaluation
import HigherReconstruction.HHBarCharLemma24

/-! The same explicitly finite coevaluation computes the action of
*every* cochain in *every* fibre.  No relative extension needed. -/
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
set_option maxHeartbeats 700000
local notation "Mₜ" => (deform ad hu gu)
open DiagonalBar.Gauge

structure GaugeData where
  H : Op k (Index k T)
  valid : Valid (source ad) (twistOdd ad hu gu).x H
  last : Valid.term (frame ad).unit H ((2*Fintype.card T)+1) = 0
  transfer : ∀ p : ℤ, ∃ P, Transfers (source ad) (twistOdd ad hu gu).x H p P

theorem gauge_exists : Nonempty (GaugeData ad hu gu) := by
  obtain ⟨w,H,e,h,j,a⟩ := Ends.build ad hu gu
  have he : w = (twistOdd ad hu gu).x := injective (e.trans (twistMatrix ad hu gu).symm)
  rw [he] at h a
  exact ⟨⟨H,h,Ends.stop (by omega : 2*Fintype.card T < (2*Fintype.card T)+1)
    _ (Ends.orbit ad j _),a⟩⟩

namespace GaugeData
variable {ad hu gu} (G : GaugeData ad hu gu)

def lift (t : k) : DiagonalBar.Gauge.Lift (twistOdd ad hu gu) (frame ad).unit t :=
  G.valid.toLift (frame ad).unit t (2*Fintype.card T) G.last

theorem formula (z : (source ad).bar.cycles p) (t : k) :
    ∃ v : (source ad).bar.cycles p,
      (source ad).bar.cls p v = changeBy ad hu gu ((source ad).bar.cls p z) t ∧
      DiagonalBar.symbol v 1 = DiagonalBar.coeval z (G.lift t).v := by
  obtain ⟨P,r⟩ := G.transfer p
  exact Transfers.specialize G.valid (frame ad).unit r (by omega : Fintype.card T / 2 ≤ (2*Fintype.card T))
    (O.cubic_expires ad hu gu) z t

theorem matrix (z : (source ad).bar.cycles p) (t : k) :
    ∃ v : DiagonalClasses.cycles ((Mₜ).full t t) (p+1),
      v.val.val = decode k T (DiagonalBar.coeval z (G.lift t).v) ∧
      DiagonalClasses.cls ((Mₜ).full t t) (p+1) v =
        atTwist Mₜ ad t p ((source ad).bar.chi p
          (changeBy ad hu gu ((source ad).bar.cls p z) t)) := by
  obtain ⟨v,hv,e⟩ := G.formula z t
  refine ⟨atMatrix Mₜ ad t ((source ad).bar.empty p v),?_,?_⟩
  · rw [← e]
    rfl
  · rw [← hv,atTwist_cls]

end GaugeData

#print axioms gauge_exists
#print axioms GaugeData.formula
#print axioms GaugeData.matrix
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
