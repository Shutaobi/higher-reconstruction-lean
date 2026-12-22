import HigherReconstruction.HR67OriginalNativeFirstSurvivingConvolution
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRingRead

/-! The coordinate restriction to the original avoiding short
paths is an onto algebra map for the same native first-jet
convolution. The actual path indices are left unchanged. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J) (k : Type) [Field k]

local notation "L" => (pathLength (q:=q))
local notation "B₁" => (OriginalNativeFirstJetRing k q)
local notation "S₁" => (OriginalNativeFirstSurvivingRing q k)
local notation "res₁" => (originalNativeFirstSurvivingRestrict q k)

def originalNativeFirstSurvivingRingRestrict : B₁ →ₐ[k] S₁ where
  toFun := res₁
  map_zero' := map_zero res₁
  map_add' := map_add res₁
  map_one' := rfl
  map_mul' := originalNativeFirstSurvivingRestrict_mul q k
  commutes' := by
    intro c
    have hB : algebraMap k B₁ c = c • (1 : B₁) := by rw [Algebra.smul_def, mul_one]
    have hS : algebraMap k S₁ c = c • (1 : S₁) := by rw [Algebra.smul_def, mul_one]
    rw [hB, hS]
    change res₁ (c • (1 : B₁)) = c • res₁ (1 : B₁)
    exact map_smul res₁ c (1 : B₁)

theorem originalNativeFirstSurvivingRingRestrict_apply (x : B₁)
    (p : OriginalNativeFirstSurvivingPath q) :
    originalNativeFirstSurvivingRingRestrict q k x p = x p.val := rfl

theorem originalNativeFirstSurvivingRingRestrict_cut_apply (x : ZeroArray k q)
    (p : OriginalNativeFirstSurvivingPath q) :
    originalNativeFirstSurvivingRingRestrict q k (JetQuotient.cut L 1 x) p = x p.val.val := rfl

theorem originalNativeFirstSurvivingRingRestrict_surjective :
    Function.Surjective (originalNativeFirstSurvivingRingRestrict q k) :=
  originalNativeFirstSurvivingRestrict_surjective q k

theorem originalNativeFirstSurvivingRingRestrict_zero_iff (x : B₁) :
    originalNativeFirstSurvivingRingRestrict q k x = 0 ↔
      ∀ p : JetQuotient.Short L 1, ¬ q.Visits none p.val.val → x p = 0 :=
  originalNativeFirstSurvivingRestrict_zero_iff q k x

#print axioms originalNativeFirstSurvivingRingRestrict_apply
#print axioms originalNativeFirstSurvivingRingRestrict_cut_apply
#print axioms originalNativeFirstSurvivingRingRestrict_surjective
#print axioms originalNativeFirstSurvivingRingRestrict_zero_iff
end HigherReconstruction.FiniteQuotient.Recognition
