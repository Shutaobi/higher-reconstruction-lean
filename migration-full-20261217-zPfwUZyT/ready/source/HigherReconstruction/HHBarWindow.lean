import HigherReconstruction.HHBarCutFunctorial
import HigherReconstruction.HHPrimitiveWindow

/-!
# §4: the actual reindexed minimal model of a good truncation

A window admits a graded section, not necessarily a chain section. On
one-letter tensors the two window identities nevertheless identify
its underlying space with the retained-letter summand. Transport of
the good-quotient comparison hence gives the unary quasi-isomorphism
for exactly the same model as in the primitive lift.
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
variable {c} {I : Type u} {N : Model k I R} (w : Window E N (c-1))


theorem window_pj (x : Letters k I) : unary w.proj.f (unary w.j x) = x := by
  have e := congrArg (fun L : Words k I →ₗ[k] Words k I => corestrict.comp (L.comp letter)) w.pj
  simp only [LinearMap.comp_assoc,Model.expand_letter] at e
  simpa only [← LinearMap.comp_assoc,Model.expand_letter,Model.corestrict_letter_id,LinearMap.id_comp,
    LinearMap.id_apply] using LinearMap.congr_fun e x

theorem window_jp (x : Letters k B) :
    unary w.j (unary w.proj.f x) = letterCut E.g (c-1) x := by
  have e := LinearMap.congr_fun w.jp (letter x)
  rw [LinearMap.comp_apply,← LinearMap.comp_apply (expand w.proj.f) letter,
    Model.expand_letter,LinearMap.comp_apply,← LinearMap.comp_apply (expand w.j) letter,
    Model.expand_letter,LinearMap.comp_apply] at e
  have h := (e.trans (diagonal_letter (letterCut E.g (c-1)) x))
  have eq := congrArg corestrict h
  simpa only [← LinearMap.comp_apply corestrict letter,Model.corestrict_letter_id,
    LinearMap.id_apply] using eq

theorem window_section (x : Letters k I) :
    letterCut E.g (c-1) (unary w.j x) = unary w.j x := by
  rw [← window_jp w,window_pj]

noncomputable def windowIso : Letters k I ≃ₗ[k] retained E c :=
  LinearEquiv.ofLinear ((letterStage E c).comp (unary w.j))
    ((unary w.proj.f).comp (retained E c).subtype)
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,Submodule.subtype_apply,window_jp w,LinearMap.id_apply]
      change letterStage E c (letterStage E c x.val).val = x
      rw [letterStage_id,letterStage_id])
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,Submodule.subtype_apply,letterStage_val,
        window_section w,window_pj,LinearMap.id_apply])

theorem windowIso_apply (x : Letters k I) :
    windowIso w x = letterStage E c (unary w.j x) := rfl

include w in
theorem window_minimal (minimal : E.d₁ = 0) : N.d₁ = 0 := by
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun (E.d₁_unary N w.proj.amap) (unary w.j x)
  rw [LinearMap.comp_apply,window_pj,minimal,LinearMap.comp_zero] at e
  exact e

noncomputable def windowUnary : Letters k I →ₗ[k] P.Trunc c :=
  (P.unaryCut c t).comp (windowIso w).toLinearMap

theorem windowUnary_chain (minimal : E.d₁ = 0) :
    (P.truncD c).comp (P.windowUnary t w) = (P.windowUnary t w).comp N.d₁ := by
  rw [windowUnary,← LinearMap.comp_assoc,P.unaryCut_chain c t minimal,
    window_minimal w minimal,LinearMap.comp_zero,LinearMap.zero_comp,LinearMap.comp_zero]

theorem windowUnary_bijective (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    Function.Bijective (Unary.onH (P.windowUnary_chain t w minimal)) := by
  have q := (Unary.bijective_iff _).mp (P.unaryCut_bijective c t minimal qi)
  apply (Unary.bijective_iff _).mpr
  rw [window_minimal w minimal]
  constructor
  · intro x _ y e
    obtain ⟨a,h⟩ := q.inj (windowIso w x) rfl y e
    refine ⟨0,(windowIso w).injective ?_⟩
    rw [LinearMap.zero_apply,map_zero]
    exact h
  · intro y hy
    obtain ⟨x,_,z,e⟩ := q.surj y hy
    refine ⟨(windowIso w).symm x,rfl,z,?_⟩
    change P.unaryCut c t (windowIso w ((windowIso w).symm x)) + _ = y
    rw [LinearEquiv.apply_symm_apply]
    exact e

#print axioms windowIso
#print axioms window_minimal
#print axioms windowUnary_bijective
end HigherReconstruction.HHBarMap.DGSide


