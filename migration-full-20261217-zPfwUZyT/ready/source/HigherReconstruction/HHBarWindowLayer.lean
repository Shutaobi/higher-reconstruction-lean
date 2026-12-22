import HigherReconstruction.HHBarWindowActions
import HigherReconstruction.HHCellLayer

/-!
# §4: identity on every retained cohomological degree

A sibling construction computes H^i(Q) by the same unary map but
represents boundaries as the range of a restricted differential.
We first identify the submodules literally, then prove the
reindexed quasi-isomorphism uses these exact cohomology coordinates.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {b q r s : ℤ} {I J K : Type u}
  {N : Model k I R} {L : Model k J R} {O : Model k K R}
  (w : Window E N q) (v : Window E L r) (z : Window E O s)


open HigherReconstruction
variable (hm : E.d₁ = 0) (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap)))
  (w₁ : Window E N (c-1)) (w₂ : Window E L (b-1)) (hc : c ≤ q+1) (hb : b ≤ q+1)


theorem semi_boundaries (i : ℤ) :
    LinearMap.range (HHSemi.boundary P i) = At.boundaries P.weight P.dQ i := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y,e⟩
    exact ⟨y.val,y.property,congrArg Subtype.val e⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩

noncomputable def semiH (i : ℤ) : HHSemi.Cohom P i ≃ₗ[k] At.H P.weight P.dQ i :=
  Submodule.quotEquivOfEq _ _ (P.semi_boundaries i)

theorem semiH_class (i : ℤ) (x : HHSemi.cycles P i) :
    P.semiH i (HHSemi.cls P i x) = (At.boundaries P.weight P.dQ i).mkQ x := rfl

include hc in
theorem atLayer_fixed (x : Top k E.g q) :
    letterCut E.g (c-1) x.val = x.val := by
  apply letterCut_fixed
  intro a ha
  have e : E.g a = q := out_weight x ha
  omega

include hc in
noncomputable def windowLayer : Top k E.g q ≃ₗ[k] Top k N.g q :=
  LinearEquiv.ofLinear (topUnary q w₁.proj.grade) (topUnary q w₁.gr)
    (by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (window_pj w₁ x.val))
    (by
      apply LinearMap.ext
      intro x
      exact Subtype.ext ((window_jp w₁ x.val).trans (atLayer_fixed hc x)))

theorem windowLayer_unary (x : Top k E.g q) :
    P.windowUnary t w₁ (windowLayer w₁ hc x).val = P.projCut c (P.unaryQ t x.val) := by
  change P.unaryCut c t (letterStage E c (unary w₁.j (unary w₁.proj.f x.val))) = _
  rw [window_jp,atLayer_fixed hc x,unaryCut_stage]

noncomputable def windowCycle (x : Top k N.g q) :
    At.cycles (P.truncW c) (P.truncD c) (q+1) :=
  P.cyclesProjection c (q+1) (Layer.lift P t hm q ((windowLayer w₁ hc).symm x))

theorem windowCycle_val (x : Top k N.g q) :
    (P.windowCycle t hm w₁ hc x).val = P.windowUnary t w₁ x.val := by
  change P.projCut c (P.unaryQ t ((windowLayer w₁ hc).symm x).val) = _
  rw [← P.windowLayer_unary t w₁ hc,LinearEquiv.apply_symm_apply]

noncomputable def windowLayerH :
    Top k N.g q ≃ₗ[k] At.H (P.truncW c) (P.truncD c) (q+1) :=
  (windowLayer w₁ hc).symm.trans ((Layer.equiv P t hm q qi).trans
    ((P.semiH (q+1)).trans (P.cohomologyCut c (q+1) hc)))

theorem windowLayerH_class (x : Top k N.g q) :
    P.windowLayerH t hm qi w₁ hc x =
      (At.boundaries (P.truncW c) (P.truncD c) (q+1)).mkQ (P.windowCycle t hm w₁ hc x) := rfl

theorem windowLayerH_full (x : Top k E.g q) :
    P.windowLayerH t hm qi w₁ hc (windowLayer w₁ hc x) =
      P.cohomologyProjection c (q+1) (P.semiH (q+1) (Layer.onH P t hm q x)) := by
  rw [windowLayerH,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem windowLayerH_natural (h : c ≤ b) (x : Top k N.g q) :
    P.cohomologyMap h (q+1) (P.windowLayerH t hm qi w₁ hc x) =
      P.windowLayerH t hm qi w₂ hb (topUnary q w₂.proj.grade (topUnary q w₁.gr x)) := by
  change P.cohomologyMap h (q+1) (P.windowLayerH t hm qi w₁ hc x) =
    P.windowLayerH t hm qi w₂ hb (windowLayer w₂ hb ((windowLayer w₁ hc).symm x))
  rw [windowLayerH_full]
  exact P.cohomologyMap_natural h (q+1)
    (P.semiH (q+1) (Layer.onH P t hm q ((windowLayer w₁ hc).symm x)))

#print axioms semiH
#print axioms windowLayer
#print axioms windowCycle_val
#print axioms windowLayerH_class
#print axioms windowLayerH_full
#print axioms windowLayerH_natural
end HigherReconstruction.HHBarMap.DGSide


