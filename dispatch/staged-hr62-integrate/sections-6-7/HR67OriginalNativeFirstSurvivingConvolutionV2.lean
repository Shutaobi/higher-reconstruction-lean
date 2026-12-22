import HigherReconstruction.HR67OriginalNativeFirstJetSurvivingMulCongr
import HigherReconstruction.HR67OriginalNativeFirstSurvivingRestriction

/-! The actual surviving short-path convolution is the same
native first-length product, using zero extension of the two inputs
and restriction of its result. It is a quotient product on
these literal paths, without any stable End kernel input. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J) (k : Type) [Field k]

local notation "L" => (pathLength (q:=q))
local notation "Jet₁" => (JetQuotient.Jet L k 1)
local notation "Keep" => OriginalNativeFirstSurvivingPath q
local notation "res₁" => (originalNativeFirstSurvivingRestrict q k)
local notation "ext₁" => (originalNativeFirstSurvivingZeroExtend q k)
local notation "mul₁" => (JetQuotient.jetProduct L (zeroBilin (k:=k) (q:=q)) 1)
local notation "native₁" => (JetQuotient.jetBilin L (zeroBilin (k:=k) (q:=q)) 1 (path_cut_mul 1))

def originalNativeFirstSurvivingMul : (Keep → k) →ₗ[k] (Keep → k) →ₗ[k] (Keep → k) where
  toFun x := LinearMap.comp res₁ (LinearMap.comp (mul₁ (ext₁ x)) ext₁)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change res₁ (mul₁ (ext₁ (x + y)) (ext₁ z)) =
      res₁ (mul₁ (ext₁ x) (ext₁ z)) + res₁ (mul₁ (ext₁ y) (ext₁ z))
    rw [map_add ext₁, map_add mul₁, LinearMap.add_apply, map_add res₁]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change res₁ (mul₁ (ext₁ (c • x)) (ext₁ y)) = c • res₁ (mul₁ (ext₁ x) (ext₁ y))
    rw [map_smul ext₁, map_smul mul₁, LinearMap.smul_apply, map_smul res₁]

theorem originalNativeFirstSurvivingMul_read (x y : Keep → k) :
    originalNativeFirstSurvivingMul q k x y = res₁ (mul₁ (ext₁ x) (ext₁ y)) := rfl

theorem originalNativeFirstSurvivingRestrict_mul (x y : Jet₁) :
    res₁ (mul₁ x y) = originalNativeFirstSurvivingMul q k (res₁ x) (res₁ y) := by
  funext p
  have hx (t : JetQuotient.Short L 1) (ht : ¬ q.Visits none t.val.val) :
      x t = ext₁ (res₁ x) t :=
    (originalNativeFirstSurvivingZeroExtend_on q k (res₁ x) (⟨t,ht⟩ : Keep)).symm
  have hy (t : JetQuotient.Short L 1) (ht : ¬ q.Visits none t.val.val) :
      y t = ext₁ (res₁ y) t :=
    (originalNativeFirstSurvivingZeroExtend_on q k (res₁ y) (⟨t,ht⟩ : Keep)).symm
  simp only [originalNativeFirstSurvivingMul_read, originalNativeFirstSurvivingRestrict_apply]
  exact originalNativeFirstJet_mul_congr_on_surviving q x (ext₁ (res₁ x)) y (ext₁ (res₁ y))
    hx hy p.val p.property

local notation "mulKeep" => (originalNativeFirstSurvivingMul q k)

def originalNativeFirstSurvivingBilin : Bilin k (Keep → k) where
  one := res₁ (Bilin.one native₁)
  mul := mulKeep
  left x := by
    obtain ⟨u, rfl⟩ := originalNativeFirstSurvivingRestrict_surjective q k x
    change mulKeep (res₁ (Bilin.one native₁)) (res₁ u) = res₁ u
    exact (originalNativeFirstSurvivingRestrict_mul q k (Bilin.one native₁) u).symm.trans
      (congrArg res₁ (Bilin.left native₁ u))
  right x := by
    obtain ⟨u, rfl⟩ := originalNativeFirstSurvivingRestrict_surjective q k x
    change mulKeep (res₁ u) (res₁ (Bilin.one native₁)) = res₁ u
    exact (originalNativeFirstSurvivingRestrict_mul q k u (Bilin.one native₁)).symm.trans
      (congrArg res₁ (Bilin.right native₁ u))
  assoc x y z := by
    obtain ⟨u, rfl⟩ := originalNativeFirstSurvivingRestrict_surjective q k x
    obtain ⟨v, rfl⟩ := originalNativeFirstSurvivingRestrict_surjective q k y
    obtain ⟨w, rfl⟩ := originalNativeFirstSurvivingRestrict_surjective q k z
    change mulKeep (mulKeep (res₁ u) (res₁ v)) (res₁ w) =
      mulKeep (res₁ u) (mulKeep (res₁ v) (res₁ w))
    have huv := originalNativeFirstSurvivingRestrict_mul q k u v
    have hvw := originalNativeFirstSurvivingRestrict_mul q k v w
    rw [← huv, ← hvw, ← originalNativeFirstSurvivingRestrict_mul q k (mul₁ u v) w,
      ← originalNativeFirstSurvivingRestrict_mul q k u (mul₁ v w)]
    exact congrArg res₁ (Bilin.assoc native₁ u v w)

abbrev OriginalNativeFirstSurvivingRing := (originalNativeFirstSurvivingBilin q k).carrier.T

#print axioms originalNativeFirstSurvivingMul_read
#print axioms originalNativeFirstSurvivingRestrict_mul
#print axioms originalNativeFirstSurvivingBilin
end HigherReconstruction.PCDual.GZ.Literal
