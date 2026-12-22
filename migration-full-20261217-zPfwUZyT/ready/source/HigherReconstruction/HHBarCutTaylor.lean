import HigherReconstruction.HHBarDGCore
import HigherReconstruction.HHBarCutRetract

/-!
# §4: the actual induced A∞ map into PᵣQ

The dg target has the signed unary and binary corestriction, with
all higher operations zero. We prove its A∞ equation using the
existing imageBar on the retained word space. The quotient on Q
is by degree c−1 boundaries in degree c, where c = −r.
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


noncomputable def cutTaylor : Words k B →ₗ[k] P.Trunc c :=
  (P.projCut c).toLinearMap.comp (P.taylorQ t)

theorem cutTaylor_apply (x : Words k B) : P.cutTaylor c t x = P.projCut c (P.taylorQ t x) := rfl

theorem cutTaylor_nil : P.cutTaylor c t (word []) = 0 := by
  rw [cutTaylor_apply,taylorQ_eq,LinearMap.comp_apply,taylor_word]
  simp

theorem cutTaylor_word (w : List B) (ne : w ≠ []) :
    P.cutTaylor c t (word w) = P.projCut c (P.unsuspend (t.f w)) := by
  rw [cutTaylor_apply,taylorQ_word _ _ _ ne]

theorem cutTaylor_grade (w : List B) :
    P.cutTaylor c t (word w) ∈ P.truncW c (degree E.g w+1) := by
  by_cases hw : w = []
  · rw [hw,cutTaylor_nil]
    exact Submodule.zero_mem _
  rw [cutTaylor_word P c t w hw]
  apply P.trunc_mem
  apply P.weight_vec
  exact fun b hb => congrArg (· + 1) (t.grade w hw b hb)

theorem cutTaylor_drop (w : List B) (hw : ¬ Retained E.g (c-1) w) :
    P.cutTaylor c t (word w) = 0 := by
  have ne : w ≠ [] := by intro e; exact hw (by simp [e,Retained])
  rw [cutTaylor_word _ _ _ w ne,← P.proj_unsuspend_cut c,
    taylor_weight_drop E.g M.g (c-1) t.f E.nonpos t.grade w hw,map_zero,map_zero]

theorem cutTaylor_factors :
    (P.cutTaylor c t).comp (stage E.g (c-1)) = P.cutTaylor c t := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply]
  by_cases keep : Retained E.g (c-1) w
  · rw [stage_word_keep _ _ _ keep]
  rw [stage_word_drop _ _ _ keep,map_zero,P.cutTaylor_drop c t w keep]

theorem cutTaylor_unit : P.cutTaylor c t (word [E.u]) = 1 := by
  rw [cutTaylor_word _ _ _ _ (by simp),t.strict.unit,P.one,map_one]

theorem cutTaylor_strict (w : List B) (hu : E.u ∈ w) (len : 2 ≤ w.length) :
    P.cutTaylor c t (word w) = 0 := by
  rw [cutTaylor_word _ _ _ _ (List.ne_nil_of_mem hu),t.strict.higher w hu len,map_zero,map_zero]

theorem cutTaylor_unary (x : Letters k B) :
    P.cutTaylor c t (letter x) = P.unaryCut c t (letterStage E c x) := by
  have e : (P.cutTaylor c t).comp letter = (P.unaryCut c t).comp (letterStage E c) := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,letter_single,one_smul,cutTaylor_word _ _ _ _ (by simp),
      unaryCut_stage,unaryQ,LinearMap.comp_apply,LinearEquiv.coe_coe,unary_single]
  exact LinearMap.congr_fun e x

theorem cutTaylor_equation :
    (P.cutTaylor c t).comp E.b =
      -((P.truncD c).comp (P.cutTaylor c t)) + quadratic E.g (P.cutTaylor c t) := by
  have h : (P.projCut c).toLinearMap.comp P.dQ =
      (P.truncD c).comp (P.projCut c).toLinearMap := LinearMap.ext (fun _ => rfl)
  rw [cutTaylor,LinearMap.comp_assoc,taylorQ_equation,LinearMap.comp_add,LinearMap.comp_neg,
    quadratic_map,← LinearMap.comp_assoc,h,LinearMap.comp_assoc]

theorem minimal_letters (E : Model k B R) (minimal : E.d₁ = 0) (a : B) : E.m [a] = 0 := by
  rw [← unary_single E.m a,← show E.d₁ = unary E.m from rfl,minimal,LinearMap.zero_apply]

theorem cutTaylor_stage (minimal : E.d₁ = 0) :
    (P.cutTaylor c t).comp (barOnStage E.g (c-1) E.m) =
      -((P.truncD c).comp (P.cutTaylor c t)) + quadratic E.g (P.cutTaylor c t) := by
  have e := stage_bar E.g (c-1) E.m E.nonpos (minimal_letters E minimal) E.grade
  rw [barOnStage_restricts] at e
  rw [← e,← LinearMap.comp_assoc,P.cutTaylor_factors]
  exact P.cutTaylor_equation c t

noncomputable def inducedTaylor : StageImage k E.g (c-1) →ₗ[k] P.Trunc c :=
  (P.cutTaylor c t).comp (StageImage k E.g (c-1)).subtype

theorem inducedTaylor_projection (x : Words k B) :
    P.inducedTaylor c t ((stage E.g (c-1)).rangeRestrict x) = P.projCut c (P.taylorQ t x) :=
  LinearMap.congr_fun (P.cutTaylor_factors c t) x

theorem inducedTaylor_equation (minimal : E.d₁ = 0) (x : StageImage k E.g (c-1)) :
    P.inducedTaylor c t
      (imageBar E.g (c-1) E.m E.nonpos (minimal_letters E minimal) E.grade x) =
    -P.truncD c (P.inducedTaylor c t x) + quadratic E.g (P.cutTaylor c t) x.val :=
  LinearMap.congr_fun (P.cutTaylor_stage c t minimal) x.val

theorem inducedTaylor_unary (x : retained E c) :
    P.inducedTaylor c t ((stage E.g (c-1)).rangeRestrict (letter x.val)) = P.unaryCut c t x := by
  change (P.cutTaylor c t).comp (stage E.g (c-1)) (letter x.val) = _
  rw [P.cutTaylor_factors,cutTaylor_unary,letterStage_id]

#print axioms cutTaylor_factors
#print axioms cutTaylor_stage
#print axioms inducedTaylor_equation
#print axioms inducedTaylor_unary
#print axioms unaryCut_bijective
end HigherReconstruction.HHBarMap.DGSide

