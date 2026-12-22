import HigherReconstruction.HHBarCharResidualProject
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

variable {R R' : Type*} [CommRing R] [CommRing R']
def crop (S : Finset I) (f : DiagonalOrdinary.E R I) : DiagonalOrdinary.E R (Rest S) :=
  (compressE R S).toLinearMap.comp (f.comp (expandE R S).toLinearMap)

def pad (S : Finset I) (f : DiagonalOrdinary.E R (Rest S)) : DiagonalOrdinary.E R I :=
  (expandE R S).toLinearMap.comp (f.comp (compressE R S).toLinearMap)

theorem crop_apply (S : Finset I) (f : DiagonalOrdinary.E R I) (z : Λ R (Rest S)) :
    crop S f z = compressE R S (f (expandE R S z)) := rfl

theorem pad_apply (S : Finset I) (f : DiagonalOrdinary.E R (Rest S)) (z : Λ R I) :
    pad S f z = expandE R S (f (compressE R S z)) := rfl

theorem crop_pad (f : DiagonalOrdinary.E R (Rest S)) : crop S (pad S f) = f := by
  apply LinearMap.ext
  intro z
  rw [crop_apply,pad_apply,pull_push,pull_push]

theorem pad_mul (f z : DiagonalOrdinary.E R (Rest S)) :
    pad S (f*z) = pad S f * pad S z := by
  apply LinearMap.ext
  intro t
  rw [Module.End.mul_apply,pad_apply,pad_apply,pad_apply,Module.End.mul_apply,pull_push]

theorem pad_add (f z : DiagonalOrdinary.E R (Rest S)) :
    pad S (f+z) = pad S f + pad S z := by
  apply LinearMap.ext
  intro t
  rw [LinearMap.add_apply,pad_apply,pad_apply,pad_apply,LinearMap.add_apply,map_add]

theorem pad_smul (f : DiagonalOrdinary.E R (Rest S)) (a : R) :
    pad S (a • f) = a • pad S f := by
  apply LinearMap.ext
  intro t
  rw [LinearMap.smul_apply,pad_apply,pad_apply,LinearMap.smul_apply,map_smul]

theorem pad_grade (S : Finset I) (f : DiagonalMixed.End R (Rest S)) (h : wt n f) :
    wt n (pad S f) := by
  refine (vector_iff _ _ _ _ _ _).mp ?_
  intro m z hz
  exact extend_grade _ _ (degree_on_vectors _ _ h _ _ (restrict_grade _ _ hz))

theorem crop_grade (S : Finset I) (f : DiagonalMixed.End R I) (h : wt n f) :
    wt n (crop S f) := by
  refine (vector_iff _ _ _ _ _ _).mp ?_
  intro m z hz
  exact restrict_grade _ _ (degree_on_vectors _ _ h _ _ (extend_grade _ _ hz))

theorem pad_vacant (f : DiagonalOrdinary.E (Target k I) (Rest S)) :
    Vacant S (pad S f) := by
  intro j hj
  constructor
  · apply LinearMap.ext
    intro z
    exact push_on _ hj
  · apply LinearMap.ext
    intro z
    rw [Module.End.mul_apply,pad_apply,rise,e,pull_wedge hj,map_zero,map_zero,LinearMap.zero_apply]

theorem pad_crop (h : Vacant S x) : pad S (crop S x) = x := by
  apply LinearMap.ext
  intro z
  rw [pad_apply,crop_apply,vacant_r h,vacant_l h]

#print axioms pad_grade
#print axioms crop_grade
#print axioms pad_crop
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
