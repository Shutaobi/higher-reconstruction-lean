import HigherReconstruction.HHBarCharCellPoint
import HigherReconstruction.HHBarCharPolyRestriction

/-!
§2.4, using a named *relative* Morita input and no external brace formula.

Morita is the surjectivity part only, for the full subcategory consisting
of object 0. Both Hom complexes are the regular right module and the
rank-one central twist. Hence the input tests membership in the closure
under shifts, arbitrary graded-split extensions and strict retracts.
The input quantifies over all relative cocycles and all odd central
sections (not only exterior cubics). The arithmetic of the perturbation,
the closure certificate and the exponential calculation are separate.
-/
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
variable [CharZero k] (M : Omission T b) (h : S ⊆ T)
  {u v : End k I} (f : _root_.Polynomial k)
set_option maxHeartbeats 650000

open HigherReconstruction.Characteristic.Envelope (Twist Cell)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

open DiagonalBar.Prism

def sectionOdd (ad : Adapted T b) (hu : u ∈ central k T) (gu : wt 1 u) : Odd (source ad) :=
  Odd.ofStrict (x:=centralLetter (p:=0) hu gu) (sectionCycle ad (p:=0) hu gu).property

def RelativeMorita (ad : Adapted T b) : Prop :=
  ∀ (M : Omission T b) (u : End k I) (hu : u ∈ central k T) (gu : wt 1 u),
    (Twist.empty (base M (Finset.Subset.refl T))).cell.Thick
      (twist M (Finset.Subset.refl T) _root_.Polynomial.X hu gu).cell →
    RestrictionOnto (sectionOdd ad hu gu)

variable (ad : Adapted T b) (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u)
local notation "Mₜ" => (deform ad hu gu)

theorem extension (morita : RelativeMorita ad) (x : (source ad).bar.HH p) :
    ∃ z : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p,
      Extends z x ∧ ∀ t : k, (source ad).bar.cls p (fiber z false t) = x := by
  refine lifts ?_ x
  exact morita Mₜ u (cube_central hu) gu (obj_thick (Finset.Subset.refl T) ad hu gu)

def changeBy (x : (source ad).bar.HH p) (t : k) :=
  (source ad).bar.expAt (Fintype.card T) (twistOdd ad hu gu).cycle x t

theorem evaluation (z : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p)
    (x : (source ad).bar.HH p) (ext : Extends z x) (t : k) :
    DiagonalClasses.cls ((Mₜ).full t t) (p+1)
        (atMatrix Mₜ ad t ((source ad).bar.empty p (fiber z true t))) =
      atTwist Mₜ ad t p ((source ad).bar.chi p (changeBy ad hu gu x t)) := by
  rw [← atTwist_cls,O.cube_exp ad hu gu z x ext]; rfl

theorem independent (z w : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p)
    (x : (source ad).bar.HH p) (ext : Extends z x) (ext' : Extends w x) (t : k) :
    DiagonalClasses.cls ((Mₜ).full t t) (p+1)
        (atMatrix Mₜ ad t ((source ad).bar.empty p (fiber z true t))) =
    DiagonalClasses.cls ((Mₜ).full t t) (p+1)
        (atMatrix Mₜ ad t ((source ad).bar.empty p (fiber w true t))) :=
  (evaluation ad hu gu z x ext t).trans (evaluation ad hu gu w x ext' t).symm

theorem lemma24 (morita : RelativeMorita ad) :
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
  obtain ⟨z,e,h⟩ := extension ad hu gu morita x
  exact ⟨z,e,fun t => ⟨h t,evaluation ad hu gu z x e t⟩⟩

#print axioms extension
#print axioms independent
#print axioms lemma24
#check lemma24
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
