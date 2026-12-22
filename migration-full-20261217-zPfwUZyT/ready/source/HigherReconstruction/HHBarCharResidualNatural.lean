import HigherReconstruction.HHBarCharResidualPad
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

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}
namespace Small
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')

theorem change_apply (f : DiagonalOrdinary.E R I) (z : Λ R I) :
    changeRing I φ f (extChange φ I z) = extChange φ I (f z) := by
  rw [← (exteriorPiBasis R I).sum_repr z]
  simp only [map_sum,ext_smul,ext_basis,map_smul,change_on_basis]

theorem change_pull (S : Finset I) (z : Λ R I) :
    extChange φ (Rest S) (compressE R S z) = compressE R' S (extChange φ I z) :=
  ext_map φ (restrictV R S) (restrictV R' S) (fun _ => rfl) z

theorem change_push (S : Finset I) (z : Λ R (Rest S)) :
    extChange φ I (expandE R S z) = expandE R' S (extChange φ (Rest S) z) := by
  refine ext_map φ (extendV R S) (extendV R' S) ?_ z
  intro v
  funext i
  change φ (if hi : i ∉ S then v ⟨i,hi⟩ else 0) =
    if hi : i ∉ S then φ (v ⟨i,hi⟩) else 0
  split <;> simp

theorem change_pad (S : Finset I) (f : DiagonalOrdinary.E R (Rest S)) :
    changeRing I φ (pad S f) = pad S (changeRing (Rest S) φ f) := by
  apply (exteriorPiBasis R' I).ext
  intro j
  rw [change_on_basis,pad_apply,change_push,← change_apply,change_pull,ext_basis,pad_apply]

theorem change_crop (S : Finset I) (f : DiagonalOrdinary.E R I) :
    changeRing (Rest S) φ (crop S f) = crop S (changeRing I φ f) := by
  apply (exteriorPiBasis R' (Rest S)).ext
  intro j
  rw [change_on_basis,crop_apply,change_pull,← change_apply,change_push,ext_basis,crop_apply]

#print axioms change_pad
#print axioms change_crop
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
