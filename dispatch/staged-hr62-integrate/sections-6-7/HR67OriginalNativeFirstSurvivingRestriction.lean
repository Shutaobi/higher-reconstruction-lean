import HigherReconstruction.GZJetHZero
import HigherReconstruction.CompletedPaths

/-! Literal restriction to native short paths avoiding the free
vertex, and its section by zero extension. These use the same
degree-zero, length-one path carrier as the original cut. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J)

local notation "L" => (pathLength (q:=q))

abbrev OriginalNativeFirstSurvivingPath :=
  {p : JetQuotient.Short L 1 // ¬ q.Visits none p.val.val}

variable (k : Type) [Field k]
local notation "Jet₁" => (JetQuotient.Jet L k 1)
local notation "Keep" => OriginalNativeFirstSurvivingPath q

def originalNativeFirstSurvivingRestrict : Jet₁ →ₗ[k] (Keep → k) :=
  LinearMap.pi fun p => LinearMap.proj p.val

def originalNativeFirstSurvivingZeroExtend : (Keep → k) →ₗ[k] Jet₁ where
  toFun f p := if h : ¬ q.Visits none p.val.val then f ⟨p,h⟩ else 0
  map_add' f g := by
    funext p
    by_cases h : ¬ q.Visits none p.val.val <;> simp [h]
  map_smul' c f := by
    funext p
    by_cases h : ¬ q.Visits none p.val.val <;> simp [h]

theorem originalNativeFirstSurvivingRestrict_apply (x : Jet₁) (p : Keep) :
    originalNativeFirstSurvivingRestrict q k x p = x p.val := rfl

theorem originalNativeFirstSurvivingZeroExtend_on (x : Keep → k) (p : Keep) :
    originalNativeFirstSurvivingZeroExtend q k x p.val = x p :=
  dif_pos p.property

theorem originalNativeFirstSurvivingZeroExtend_off (x : Keep → k) (p : JetQuotient.Short L 1)
    (h : q.Visits none p.val.val) :
    originalNativeFirstSurvivingZeroExtend q k x p = 0 :=
  dif_neg (fun ha => ha h)

theorem originalNativeFirstSurvivingRestrict_leftInverse :
    Function.LeftInverse (originalNativeFirstSurvivingRestrict q k)
      (originalNativeFirstSurvivingZeroExtend q k) := by
  intro x
  funext p
  exact originalNativeFirstSurvivingZeroExtend_on q k x p

theorem originalNativeFirstSurvivingRestrict_surjective :
    Function.Surjective (originalNativeFirstSurvivingRestrict q k) :=
  fun x => ⟨originalNativeFirstSurvivingZeroExtend q k x,
    originalNativeFirstSurvivingRestrict_leftInverse q k x⟩

theorem originalNativeFirstSurvivingRestrict_zero_iff (x : Jet₁) :
    originalNativeFirstSurvivingRestrict q k x = 0 ↔
      ∀ p : JetQuotient.Short L 1, ¬ q.Visits none p.val.val → x p = 0 := by
  constructor
  · intro h p hp
    exact congrFun h (⟨p,hp⟩ : Keep)
  · intro h
    funext p
    exact h p.val p.property

#print axioms originalNativeFirstSurvivingRestrict_apply
#print axioms originalNativeFirstSurvivingZeroExtend_on
#print axioms originalNativeFirstSurvivingZeroExtend_off
#print axioms originalNativeFirstSurvivingRestrict_leftInverse
#print axioms originalNativeFirstSurvivingRestrict_surjective
#print axioms originalNativeFirstSurvivingRestrict_zero_iff
end HigherReconstruction.PCDual.GZ.Literal
