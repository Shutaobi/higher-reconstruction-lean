import HigherReconstruction.HHBarCharGaugeConclusion
import HigherReconstruction.HHBarCharSpliceExtension
import HigherReconstruction.HHBarCharSpliceRecover

/-! §2.4: explicit extension for every relative polynomial cocycle
on the untwisted object. No relative Morita input, no bound on
the allowed arity, and no change of representative at object zero. -/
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
set_option maxHeartbeats 500000
local notation "Mₜ" => (deform ad hu gu)
open DiagonalBar.Gauge

open DiagonalBar.Prism
local instance infiniteZero {K : Type*} [Field K] [CharZero K] : Infinite K :=
  Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective


namespace GaugeData
variable {ad hu gu} (G : GaugeData ad hu gu)
local notation "ω" => (twistOdd ad hu gu)

theorem poly : K.Polys.Poly (fun t => (G.lift t).v) :=
  DiagonalBar.Splice.poly_jet (frame ad).unit G.H (2*Fintype.card T)

def gauge_system (x : PolyZ (source ad) p) : DiagonalBar.Splice.System ω p :=
  DiagonalBar.Splice.spread G.lift G.poly x

theorem exact_input (x : PolyZ (source ad) p) (r : ℕ) :
    (G.gauge_system x).relative.restriction false r = x.z r :=
  DiagonalBar.Splice.strict_extension G.lift G.poly x r

theorem at_source (x : PolyZ (source ad) p) (t : k) :
    fiber (G.gauge_system x).relative false t = x.specialize t := by
  apply DiagonalBar.Splice.symbol_inj
  apply ext_word
  intro w
  rw [DiagonalBar.Splice.System.recover_basis]
  change ev (DiagonalBar.Splice.readout (G.lift t) (x.specialize t)) false _ = _
  rw [DiagonalBar.Splice.read_false _ _ _ (DiagonalBar.Splice.mono_valid _ _ _),
    DiagonalBar.Splice.mono_tensor]

theorem at_target (x : PolyZ (source ad) p) (t : k) :
    DiagonalBar.symbol (fiber (G.gauge_system x).relative true t) 1 =
      (G.lift t).action (x.specialize t) (frame ad).unit.e := by
  have e := (G.gauge_system x).recover_ev true t [] (by intro a h; cases h)
  rw [(G.lift t).action_unit]
  exact e.symm.trans (DiagonalBar.Splice.readout_ev (G.lift t) (x.specialize t) true [])

theorem specialized (x : PolyZ (source ad) p) (t : k) :
    ∃ v : DiagonalClasses.cycles ((Mₜ).full t t) (p+1),
      v.val.val = decode k T (DiagonalBar.symbol
        (fiber (G.gauge_system x).relative true t) 1) ∧
      DiagonalClasses.cls ((Mₜ).full t t) (p+1) v =
        atTwist Mₜ ad t p ((source ad).bar.chi p
          (changeBy ad hu gu ((source ad).bar.cls p (x.specialize t)) t)) := by
  rw [G.at_target,(G.lift t).action_unit]
  exact G.matrix (x.specialize t) t
end GaugeData

theorem restriction_onto : RestrictionOnto (twistOdd ad hu gu) := by
  obtain ⟨G⟩ := gauge_exists ad hu gu
  exact DiagonalBar.Splice.onto G.lift G.poly

theorem extension24 (x : (source ad).bar.HH p) :
    ∃ z : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p,
      Extends z x ∧ ∀ t : k, (source ad).bar.cls p (fiber z false t) = x :=
  lifts (restriction_onto ad hu gu) x

theorem lemma24Internal :
    (∀ (S : Finset I) (h : S ⊆ T),
      (obj h ad hu gu false).cell.Thick (obj h ad hu gu true).cell) ∧
    (∀ i j : Bool, DiagonalTower.Quasi ((Mₜ).includeP i j)) ∧
    (∀ s t : k, DiagonalTower.Quasi ((Mₜ).inclusion s t)) ∧
    ∀ (p : ℤ) (x : (source ad).bar.HH p), ∃ z : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p,
      Extends z x ∧ ∀ t : k,
        (source ad).bar.cls p (fiber z false t) = x ∧
        DiagonalClasses.cls ((Mₜ).full t t) (p+1)
          (atMatrix Mₜ ad t ((source ad).bar.empty p (fiber z true t))) =
        atTwist Mₜ ad t p ((source ad).bar.chi p (changeBy ad hu gu x t)) := by
  refine ⟨fun _ h => obj_thick h ad hu gu,(Mₜ).all_four.1,(Mₜ).all_four.2,?_⟩
  intro p x
  obtain ⟨z,e,h⟩ := extension24 ad hu gu x
  exact ⟨z,e,fun t => ⟨h t,evaluation ad hu gu z x e t⟩⟩



#print axioms restriction_onto
#print axioms extension24
#print axioms GaugeData.exact_input
#print axioms GaugeData.specialized
#print axioms lemma24Internal
#check lemma24Internal
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
