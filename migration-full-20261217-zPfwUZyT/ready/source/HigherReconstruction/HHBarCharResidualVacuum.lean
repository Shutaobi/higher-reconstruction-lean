import HigherReconstruction.HHBarCharResidualExpand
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

variable (S : Finset I)
variable (f : Rest S → P k (Rest S))

abbrev C (k : Type*) [Field k] (S : Finset I) := Compression.all k S

theorem vac_eq : (C k S).P₀ = pad S (1 : DiagonalOrdinary.E (Target k I) (Rest S)) := by
  have e : crop S (C k S).P₀ = 1 := by
    apply LinearMap.ext
    intro z
    rw [crop_apply,(C k S).lift _ (fun i hi => push_on _ hi),pull_push,Module.End.one_apply]
  rw [← e,pad_crop (core_vacant (Finset.Subset.refl S) (C k S).proj_mem)]

theorem expand_unit : expand S (1 : ordinary k (Rest S)) = (C k S).P₀ := by
  rw [expand,map_one,vac_eq]

theorem compress_vac (z : Λ (Target k I) I) :
    compressE (Target k I) S ((C k S).P₀ z) = compressE (Target k I) S z := by
  rw [vac_eq,pad_apply,Module.End.one_apply,pull_push]

def intoCorner (n : ℤ) : (ordinaryK f).X n ≃ₗ[k] core k S S n where
  toFun x := ⟨expand S x.val,expand_mem x.property⟩
  invFun x := ⟨shrink S x.val,shrink_grade x.property⟩
  left_inv x := Subtype.ext (shrink_expand x.val)
  right_inv x := Subtype.ext (expand_shrink x.property)
  map_add' x y := Subtype.ext (expand_add x.val y.val)
  map_smul' a x := Subtype.ext (expand_smul a x.val)

def act (n : ℤ) : (ordinaryK f).X n ≃ₗ[k] core k S ∅ n :=
  (intoCorner S f n).trans ((C k S).app n).symm

def intoBody (n : ℤ) : (ordinaryK f).X n ≃ₗ[k] body k S S n :=
  (act S f n).trans (LinearEquiv.ofEq _ _ (body_core k S n).symm)

theorem entry (x : (ordinaryK f).X n) :
    (C k S).P₀ * (intoBody S f n x).val = expand S x.val := by
  change (C k S).P₀ * (act S f n x).val = _
  rw [← (C k S).entry]
  change ((C k S).app n (((C k S).app n).symm (intoCorner S f n x))).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem body_inj {x z : ordinary k I} (hx : x ∈ body k S S n) (hz : z ∈ body k S S n)
    (e : (C k S).P₀*x = (C k S).P₀*z) : x=z := by
  rw [body_core] at hx hz
  have t : (C k S).app n ⟨x,hx⟩ = (C k S).app n ⟨z,hz⟩ := by
    apply Subtype.ext
    rw [(C k S).entry,(C k S).entry]
    exact e
  exact congrArg Subtype.val (((C k S).app n).injective t)

theorem body_product {x z : ordinary k I} (hx : x ∈ body k S S p) (hz : z ∈ body k S S q) :
    (C k S).P₀ * (x*z) = (C k S).P₀ * x * ((C k S).P₀ * z) := by
  rw [body_core] at hx hz
  have e := (C k S).product hx hz
  rw [(C k S).entry,(C k S).entry,(C k S).entry] at e
  exact e

#print axioms intoBody
#print axioms entry
#print axioms body_product
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
