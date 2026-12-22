import HigherReconstruction.PeifferCountRead
/-! # Corestrict the bar chain identity and keep exactly the same Taylor columns -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000

namespace Reverse
variable (a : KoszulModel.Arrow b e g₀ m)


theorem left_right (w : List A) :
    taylor a.f (insertionBar g₀ m (word w)) =
    taylor (operations b e) (expand a.f (word w)) := by
  rw [← corestrict_expand,← corestrict_insertion (graded k I e),
    LinearMap.comp_apply,LinearMap.comp_apply,
    ← LinearMap.comp_apply (expand a.f),a.chain,LinearMap.comp_apply]

theorem equation (hm : Minimal g₀ m) :
    Taylor b e g₀ m (readings a) := by
  refine ⟨?_,homogeneous a,?_⟩
  · rw [readings,a.empty,map_zero]
  · intro w
    rw [← weight a (inserted hm w),left_right,at_word _ (no_higher b e) _ a.empty,
      map_add,linear,map_list_sum,List.map_map,quadratic]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,r⟩ h
    exact signed a (mem_splits.mp h)

theorem roundtrip (hm : Minimal g₀ m) :
    terms (equation a hm) = a.f := by
  funext w
  exact decode_inj b e (degree g₀ w + 1) (encode_mem _ _) (member a w)
    (terms_dec (equation a hm) w)

#print axioms equation
#print axioms roundtrip

end Reverse

end HigherReconstruction.ContactDescent.Small.Bridge

