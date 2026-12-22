import HigherReconstruction.HHBarCharResidualNatural
import HigherReconstruction.HHBarCharResidualScalar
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

def expand (S : Finset I) (f : ordinary k (Rest S)) : ordinary k I :=
  pad S (changeRing (Rest S) (inlineL k S) f)

def shrink (S : Finset I) (f : ordinary k I) : ordinary k (Rest S) :=
  changeRing (Rest S) (shrinkL k S) (crop S f)

theorem expand_mul (f g : ordinary k (Rest S)) :
    expand S (f*g) = expand S f * expand S g := by
  rw [expand,map_mul,pad_mul];rfl

theorem expand_add (f g : ordinary k (Rest S)) :
    expand S (f+g) = expand S f + expand S g := by
  rw [expand,map_add,pad_add];rfl

theorem expand_scalar (r : Target k (Rest S)) (f : ordinary k (Rest S)) :
    expand S (r • f) = inlineL k S r • expand S f := by
  rw [expand,change_smul,pad_smul];rfl

theorem expand_smul (a : k) (f : ordinary k (Rest S)) :
    expand S (a • f) = a • expand S f := by
  rw [coeff_smul,expand_scalar,inline_parameter,coeff_smul]

theorem expand_period (d : ℤ) (f : ordinary k (Rest S)) :
    expand S (uPow k (Rest S) d • f) = uPow k I d • expand S f := by
  rw [expand_scalar,inline_u]

theorem shrink_expand (f : ordinary k (Rest S)) : shrink S (expand S f) = f := by
  rw [shrink,expand,crop_pad]
  refine coeffs_ext fun a d => ?_
  rw [change_coeffs,change_coeffs,shrink_inlineL]

theorem expand_shrink (hx : x ∈ core k S S n) : expand S (shrink S x) = x := by
  rw [expand,shrink,← change_pad,← change_pad,pad_crop (core_vacant (Finset.Subset.refl S) hx)]
  refine coeffs_ext fun a d => ?_
  rw [change_coeffs,change_coeffs]
  apply Finsupp.ext
  intro l
  rw [inline_shrinkL]
  apply erase_whole
  intro i hi
  have h := congrArg (fun f : ordinary k I => coeffs f a d l) (hx.2 i hi).1
  dsimp only at h
  rwa [wipe,change_coeffs,eraseL_apply] at h

theorem expand_wipe (hi : i ∈ S) (f : ordinary k (Rest S)) :
    wipe k i (expand S f) = expand S f := by
  rw [expand,wipe,← change_pad]
  have h : changeRing I (eraseL k i) (changeRing I (inlineL k S) (pad S f)) =
      changeRing I (inlineL k S) (pad S f) := by
    refine coeffs_ext fun a d => ?_
    rw [change_coeffs,change_coeffs,fixed_up hi]
  exact h

theorem expand_mem {f : ordinary k (Rest S)} (h : wt n f) :
    expand S f ∈ core k S S n := by
  refine ⟨pad_grade _ _ (laurent_grade _ _ h),fun i hi => ⟨expand_wipe hi f,?_⟩⟩
  rw [Mode,if_pos hi]
  exact pad_vacant _ i hi

theorem shrink_grade (hx : x ∈ core k S S n) : wt n (shrink S x) :=
  laurent_grade _ _ (crop_grade _ _ hx.1)

#print axioms expand_mem
#print axioms shrink_expand
#print axioms expand_shrink
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
