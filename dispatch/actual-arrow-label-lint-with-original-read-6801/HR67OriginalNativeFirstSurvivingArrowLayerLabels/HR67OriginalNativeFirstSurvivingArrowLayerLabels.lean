import HigherReconstruction.HR67OriginalNativeFirstSurvivingArrowLayer
import HigherReconstruction.HR67OriginalNativeFirstSurvivingArrowLabel

/-! The nonempty surviving short paths are labelled by the actual
original arrows with both endpoints at some (). No choice of a new
alphabet or of a basis in the original End algebra is made. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J)

abbrev OriginalNativeFirstSurvivingLoopLabel :=
  { a : J // q.src a = some () ∧ q.dst a = some () }

local notation "Γq" => (gamma q)
local notation "Lab" => OriginalNativeFirstSurvivingLoopLabel q
local notation "Arrow" => OriginalNativeFirstSurvivingArrowPath Γq

def originalNativeFirstSurvivingArrowPathOfLabel (a : Lab) : Arrow := by
  let p : (gamma q).Path := ⟨some (), [original a.val], by
    change q.src a.val = some () ∧ True
    exact ⟨a.property.1,trivial⟩⟩
  let z : PathDegree Γq 0 := ⟨p,rfl⟩
  let s : JetQuotient.Short (pathLength (q:=Γq)) 1 := ⟨z, Nat.le_refl 1⟩
  have h : ¬ (gamma q).Visits none s.val.val :=
    (originalNativeFirstShort_missNone_iff Γq s).mpr ⟨rfl,a.property.2⟩
  refine ⟨⟨s,h⟩, ?_⟩
  change [original a.val] ≠ []
  simp

theorem originalNativeFirstSurvivingArrowPathOfLabel_arrows (a : Lab) :
    (originalNativeFirstSurvivingArrowPathOfLabel q a).val.val.val.val.arrows = [original a.val] := rfl

theorem originalNativeFirstSurvivingArrowPathOfLabel_bijective :
    Function.Bijective (originalNativeFirstSurvivingArrowPathOfLabel q) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    have hw : ([original a.val] : List (Letter (Option Unit) J)) = [original b.val] :=
      congrArg (fun p : Arrow => p.val.val.val.val.arrows) hab
    have ha : original a.val = original b.val := (List.cons.inj hw).1
    exact Sum.inl.inj (Sum.inl.inj ha)
  · intro p
    obtain ⟨a, hw, hs, ht⟩ :=
      originalNativeFirstSurvivingNonempty_originalArrow q p.val.val p.val.property p.property
    refine ⟨⟨a,hs,ht⟩, Subtype.ext (originalNativeFirstSurvivingPath_ext Γq _ _ ?_ ?_)⟩
    · exact ((originalNativeFirstShort_missNone_iff Γq p.val.val).mp p.val.property).1.symm
    · exact hw.symm

def originalNativeFirstSurvivingArrowLabelEquiv : Lab ≃ Arrow :=
  Equiv.ofBijective (originalNativeFirstSurvivingArrowPathOfLabel q)
    (originalNativeFirstSurvivingArrowPathOfLabel_bijective q)

variable (k : Type) [Field k]
local notation "E₁" => (originalNativeFirstSurvivingArrowLabelEquiv q)

def originalNativeFirstSurvivingLabelCoeffEquiv : (Arrow → k) ≃ₗ[k] (Lab → k) where
  toFun f a := f (E₁ a)
  invFun f p := f ((Equiv.symm E₁) p)
  left_inv f := funext fun p => congrArg f (Equiv.apply_symm_apply E₁ p)
  right_inv f := funext fun a => congrArg f (Equiv.symm_apply_apply E₁ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def originalNativeFirstSurvivingArrowLayerLabelEquiv :
    originalNativeFirstSurvivingArrowLayer Γq k ≃ₗ[k] (Lab → k) :=
  (originalNativeFirstSurvivingArrowLayerEquiv Γq k).trans
    (originalNativeFirstSurvivingLabelCoeffEquiv q k)

theorem originalNativeFirstSurvivingArrowLayerLabelEquiv_apply
    (x : originalNativeFirstSurvivingArrowLayer Γq k) (a : Lab) :
    originalNativeFirstSurvivingArrowLayerLabelEquiv q k x a =
      x.val (originalNativeFirstSurvivingArrowPathOfLabel q a).val := rfl

#print axioms originalNativeFirstSurvivingArrowPathOfLabel_arrows
#print axioms originalNativeFirstSurvivingArrowPathOfLabel_bijective
#print axioms originalNativeFirstSurvivingArrowLayerLabelEquiv_apply
end HigherReconstruction.PCDual.GZ.Literal
