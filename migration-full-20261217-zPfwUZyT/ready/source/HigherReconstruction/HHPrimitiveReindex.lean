import HigherReconstruction.HHPrimitiveCut

/-!
# §4: the suspended bar operation on the reindexed cutoff

The sign is unchanged by forgetting the proof of retention. Projection
is a chain map because stage_insertion holds for minimal models; no
chain-map property is assumed for the graded inclusion.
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

def ops (M : Model k A R) (q : ℤ) (l : List (Index M.g q)) :=
  clip k M.g q (M.m (l.map Subtype.val))

theorem degree_map (g : A → ℤ) (q : ℤ) (l : List (Index g q)) :
    degree g (l.map Subtype.val) = degree (grade g q) l := by
  simp only [degree,List.map_map]
  rfl

theorem splits_map (f : A → B) (w : List A) :
    splits (w.map f) = (splits w).map (fun p => (p.1.map f,p.2.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,splits,ih,List.map_map]
    rfl

theorem sites_map (f : A → B) (w : List A) :
    insertionSites (w.map f) =
      (insertionSites w).map (fun p => (p.1.map f,p.2.1.map f,p.2.2.map f)) := by
  unfold insertionSites
  rw [splits_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro ⟨l,r⟩ _
  simp only [splits_map,List.filter_map,List.map_map,Function.comp_def,List.isEmpty_map]

theorem up_injective (g : A → ℤ) (q : ℤ) :
    Function.Injective (expand (up k g q)) := by
  have e : Function.LeftInverse (expand (down k g q)) (expand (up k g q)) :=
    fun x => LinearMap.congr_fun (down_up g q) x
  exact e.injective

theorem up_insert (M : Model k A R) (q : ℤ) :
    (expand (up k M.g q)).comp (insertionBar (grade M.g q) (ops M q)) =
      (insertionBar M.g (truncateTaylor M.g q M.m)).comp (expand (up k M.g q)) := by
  apply ext_word
  intro l
  rw [LinearMap.comp_apply,LinearMap.comp_apply,up_word,
      insertionBar_word,insertionBar_word,sites_map,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨a,w,b⟩ _
  simp only [Function.comp_apply,insertAt,degree_map,map_smul]
  have expand_up : expand (up k M.g q) = (diagonal (raw k M.g q)).toLinearMap :=
    straight_expand _
  have forget (r : List (Index M.g q)) :
      diagonal (raw k M.g q) (word r) = word (r.map Subtype.val) := by
    have h := up_word (k := k) M.g q r
    rwa [expand_up] at h
  rw [expand_up,AlgHom.toLinearMap_apply,map_mul,map_mul,forget,forget,
      diagonal_letter,ops,show raw k M.g q (clip k M.g q (M.m (w.map Subtype.val))) =
        truncateTaylor M.g q M.m (w.map Subtype.val) from
          LinearMap.congr_fun (raw_clip M.g q) _]

theorem down_chain (M : Model k A R) (q : ℤ) (minimal : ∀ a, M.m [a] = 0) :
    (insertionBar (grade M.g q) (ops M q)).comp (expand (down k M.g q)) =
      (expand (down k M.g q)).comp M.b := by
  let i := expand (up k M.g q)
  have e : i.comp ((insertionBar (grade M.g q) (ops M q)).comp (expand (down k M.g q))) =
      i.comp ((expand (down k M.g q)).comp M.b) := by
    unfold i
    rw [← LinearMap.comp_assoc,up_insert,LinearMap.comp_assoc,up_down,
      ← LinearMap.comp_assoc,up_down,Model.b,stage_insertion M.g q M.m M.nonpos minimal M.grade]
  exact LinearMap.ext fun x => up_injective M.g q (LinearMap.congr_fun e x)

theorem square (M : Model k A R) (q : ℤ) (minimal : ∀ a, M.m [a] = 0) :
    (insertionBar (grade M.g q) (ops M q)).comp (insertionBar (grade M.g q) (ops M q)) = 0 := by
  let b := insertionBar (grade M.g q) (ops M q)
  let π := expand (down k M.g q)
  let j := expand (up k M.g q)
  have h : b.comp π = π.comp M.b := down_chain M q minimal
  have sq : M.b.comp M.b = 0 := M.square
  change b.comp b = 0
  calc
    _ = (b.comp b).comp (π.comp j) := by rw [show π.comp j = LinearMap.id from down_up _ _,LinearMap.comp_id]
    _ = 0 := by
      rw [← LinearMap.comp_assoc,LinearMap.comp_assoc π b b,h,← LinearMap.comp_assoc,
        h,LinearMap.comp_assoc M.b M.b π,sq,LinearMap.comp_zero,LinearMap.zero_comp]

#print axioms up_insert
#print axioms down_chain
#print axioms square
end Cut
end HigherReconstruction.HHPrimitive

