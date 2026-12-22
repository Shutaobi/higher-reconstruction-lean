import HigherReconstruction.HHPrimitiveWindow
import HigherReconstruction.HHPrimitiveLowerPull

/-!
# §4: passing Taylor arrays through the retained bases

The output projection is applied coefficientwise. The input section
just forgets the proof of retention. Their expansions are the literal
composites, not arbitrary comparison maps.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

namespace Cut
variable {f : Arrays k A B}
def push (h : B → ℤ) (q : ℤ) (f : Arrays k A B) : Arrays k A (Index h q) :=
  fun w => clip k h q (f w)

def pre (g : A → ℤ) (q : ℤ) (f : Arrays k A B) : Arrays k (Index g q) B :=
  fun w => f (w.map Subtype.val)

theorem cuts_map (a : A → B) (w : List A) :
    cuts (w.map a) = (cuts w).map (List.map (List.map a)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,cuts_cons,ih,cuts_cons,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    cases p <;> rfl

theorem expand_push (h : B → ℤ) (q : ℤ) (f : Arrays k A B) :
    expand (push h q f) = (expand (down k h q)).comp (expand f) := by
  symm
  apply ext_word
  intro w
  simp only [LinearMap.comp_apply,expand_word,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [Function.comp_apply,down,straight_expand,AlgHom.toLinearMap_apply,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s _
  exact diagonal_letter _ _

theorem expand_pre (g : A → ℤ) (q : ℤ) (f : Arrays k A B) :
    expand (pre g q f) = (expand f).comp (expand (up k g q)) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,up_word,expand_word,expand_word,cuts_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply,List.map_map]
  rfl

theorem lift_push (h : B → ℤ) (q r : ℤ) (f : Arrays k A B) :
    zeroLift (grade h q) r (push h q f) =
      (expand (down k h q)).comp (zeroLift h r f) := by
  unfold zeroLift
  rw [← expand_push]
  apply congrArg expand
  funext w
  ext b
  rw [truncateTaylor,push,push,truncateTaylor,letterCut_apply,clip_eval,clip_eval,letterCut_apply]
  rfl

theorem lift_pre (g : A → ℤ) (h : B → ℤ) (q r : ℤ) (f : Arrays k A B) :
    zeroLift h r (pre g q f) = (zeroLift h r f).comp (expand (up k g q)) :=
  expand_pre g q (truncateTaylor h (r+1) f)

theorem up_stage (g : A → ℤ) (q r : ℤ) :
    (expand (up k g q)).comp (stage (grade g q) r) =
      (stage g r).comp (expand (up k g q)) := by
  apply ext_word
  intro w
  have keep : Retained (grade g q) r w ↔ Retained g r (w.map Subtype.val) := by
    constructor
    · intro h a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact h b hb
    · exact fun h b hb => h _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,up_word]
  by_cases h : Retained (grade g q) r w
  · rw [stage_word_keep _ _ _ h,up_word,stage_word_keep _ _ _ (keep.mp h)]
  · rw [stage_word_drop _ _ _ h,map_zero,stage_word_drop _ _ _ (mt keep.mpr h)]

theorem down_stage (g : A → ℤ) (q r : ℤ) :
    (stage (grade g q) r).comp (expand (down k g q)) =
      (expand (down k g q)).comp (stage g r) := by
  have eq : (expand (up k g q)).comp ((stage (grade g q) r).comp (expand (down k g q))) =
      (expand (up k g q)).comp ((expand (down k g q)).comp (stage g r)) := by
    rw [← LinearMap.comp_assoc,up_stage,LinearMap.comp_assoc,up_down,← LinearMap.comp_assoc,up_down]
    rcases le_total q r with h | h
    · exact (stages_comp g q r h).1.trans (stages_comp g q r h).2.symm
    · exact (stages_comp g r q h).2.trans (stages_comp g r q h).1.symm
  exact LinearMap.ext fun x => up_injective g q (LinearMap.congr_fun eq x)

variable (M : Model k A R) (m : ∀ a, M.m [a] = 0) (h : q ≤ -1)

include m in
theorem down_bar (r : ℤ) :
    (barOnStage (grade M.g q) r (ops M q)).comp (expand (down k M.g q)) =
      (expand (down k M.g q)).comp (barOnStage M.g r M.m) := by
  have s := stage_insertion (grade M.g q) r (ops M q) (fun a => M.nonpos a.val)
      (ops_min M m) (ops_grade M)
  rw [barOnStage,← s,LinearMap.comp_assoc,down_chain M q m,← LinearMap.comp_assoc,down_stage,
      LinearMap.comp_assoc,Model.b,stage_insertion _ _ _ M.nonpos m M.grade]
  rfl

include m in
theorem up_bar (r : ℤ) (hr : q ≤ r) :
    (expand (up k M.g q)).comp (barOnStage (grade M.g q) r (ops M q)) =
      (barOnStage M.g r M.m).comp (expand (up k M.g q)) := by
  let i := expand (up k M.g q)
  let π := expand (down k M.g q)
  let b := barOnStage M.g r M.m
  have fixed : (stage M.g q).comp b = b := by
    have hit : (stage M.g r).comp b = b := barOnStage_hits_stage _ _ _ M.nonpos m M.grade
    conv => lhs; rw [← hit,← LinearMap.comp_assoc,(stages_comp M.g q r hr).2]
    exact hit
  have comm : π.comp b = (barOnStage (grade M.g q) r (ops M q)).comp π := (down_bar M m r).symm
  have inv : π.comp i = LinearMap.id := down_up _ _
  change i.comp _ = b.comp i
  calc
    _ = i.comp (((barOnStage (grade M.g q) r (ops M q)).comp π).comp i) := by
      rw [LinearMap.comp_assoc i π _,inv,LinearMap.comp_id]
    _ = b.comp i := by
      rw [← comm,← LinearMap.comp_assoc,← LinearMap.comp_assoc b π i,
        show i.comp π = stage M.g q from up_down _ _,fixed]

#print axioms expand_push
#print axioms expand_pre
#print axioms down_bar
#print axioms up_bar
end Cut
end HigherReconstruction.HHPrimitive

