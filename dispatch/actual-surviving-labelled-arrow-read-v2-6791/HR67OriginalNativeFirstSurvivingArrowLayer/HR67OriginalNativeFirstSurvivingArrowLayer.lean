import HigherReconstruction.HR67OriginalNativeFirstSurvivingPathIdentity

/-! On the actual surviving short coefficients the augmentation
kernel is exactly the additive layer on nonempty paths. This
uses the original surviving empty path and zero-extension, not a
change of the basis or any multiplication claim. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J)
local notation "Keep" => OriginalNativeFirstSurvivingPath q

abbrev OriginalNativeFirstSurvivingArrowPath :=
  { p : Keep // p.val.val.val.arrows ≠ [] }

variable (k : Type) [Field k]
local notation "Arrow" => OriginalNativeFirstSurvivingArrowPath q
local notation "aug₁" => (originalNativeFirstSurvivingAugment q k)

def originalNativeFirstSurvivingArrowRestrict : (Keep → k) →ₗ[k] (Arrow → k) :=
  LinearMap.pi fun p => LinearMap.proj p.val

def originalNativeFirstSurvivingArrowZeroExtend : (Arrow → k) →ₗ[k] (Keep → k) where
  toFun f p := if hp : p.val.val.val.arrows ≠ [] then f ⟨p,hp⟩ else 0
  map_add' f g := by
    funext p
    by_cases hp : p.val.val.val.arrows = [] <;> simp [hp]
  map_smul' c f := by
    funext p
    by_cases hp : p.val.val.val.arrows = [] <;> simp [hp]

local notation "resA" => (originalNativeFirstSurvivingArrowRestrict q k)
local notation "extA" => (originalNativeFirstSurvivingArrowZeroExtend q k)

theorem originalNativeFirstSurvivingArrowRestrict_zeroExtend (f : Arrow → k) :
    resA (extA f) = f := by
  funext p
  exact dif_pos p.property

theorem originalNativeFirstSurvivingArrowZeroExtend_augment (f : Arrow → k) :
    aug₁ (extA f) = 0 := by
  let p : Keep := originalNativeFirstSurvivingEmpty q
  have hp : p.val.val.val.arrows = [] := rfl
  change (if h : p.val.val.val.arrows ≠ [] then f ⟨p,h⟩ else 0) = 0
  exact dif_neg (fun h : p.val.val.val.arrows ≠ [] => h hp)

theorem originalNativeFirstSurvivingArrowZeroExtend_restrict_of_augment_zero
    (x : Keep → k) (h : aug₁ x = 0) : extA (resA x) = x := by
  funext p
  change (if hp : p.val.val.val.arrows ≠ [] then resA x ⟨p,hp⟩ else 0) = x p
  by_cases hp : p.val.val.val.arrows = []
  · have he := originalNativeFirstSurvivingEmpty_eq_of_nil q p hp
    have hzero : x p = 0 := (congrArg x he).trans h
    exact (dif_neg (fun hn => hn hp)).trans hzero.symm
  · exact dif_pos hp

def originalNativeFirstSurvivingArrowLayer : Submodule k (Keep → k) := LinearMap.ker aug₁

local notation "K₁" => (originalNativeFirstSurvivingArrowLayer q k)

def originalNativeFirstSurvivingArrowLayerEquiv : K₁ ≃ₗ[k] (Arrow → k) where
  toFun x := resA x.val
  invFun f := ⟨extA f, LinearMap.mem_ker.mpr (originalNativeFirstSurvivingArrowZeroExtend_augment q k f)⟩
  left_inv x := Subtype.ext (originalNativeFirstSurvivingArrowZeroExtend_restrict_of_augment_zero
    q k x.val (LinearMap.mem_ker.mp x.property))
  right_inv f := originalNativeFirstSurvivingArrowRestrict_zeroExtend q k f
  map_add' x y := map_add resA x.val y.val
  map_smul' c x := map_smul resA c x.val

theorem originalNativeFirstSurvivingArrowLayerEquiv_apply (x : K₁) (p : Arrow) :
    originalNativeFirstSurvivingArrowLayerEquiv q k x p = x.val p.val := rfl

#print axioms originalNativeFirstSurvivingArrowRestrict_zeroExtend
#print axioms originalNativeFirstSurvivingArrowZeroExtend_augment
#print axioms originalNativeFirstSurvivingArrowZeroExtend_restrict_of_augment_zero
#print axioms originalNativeFirstSurvivingArrowLayerEquiv_apply
end HigherReconstruction.PCDual.GZ.Literal
