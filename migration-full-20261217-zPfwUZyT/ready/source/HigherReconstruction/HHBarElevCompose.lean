import HigherReconstruction.HHBarElevQuasi
import HigherReconstruction.HHBarRouteExtract
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Precomposing any endpoint map by an unmarked chain-coalgebra
equivalence. The target may have a nonzero unary differential. -/
namespace Route
variable {m : List A → Letters k A} {r : List B → Letters k B}
    {t : C → ℤ} {s : List C → Letters k C}
    (E : Route g h m r) (f : List B → Letters k C)

def before (w : List A) := corestrict (expand f (E.e (word w)))

theorem before_nil : E.before f [] = 0 := by
  rw [before,word_nil,E.unit,show expand f 1 = 1 from expand_empty _]
  exact (corestrict_word []).trans rfl

theorem before_expansion : expand (E.before f) = (expand f).comp E.e.toLinearMap := by
  have ec : ((expand f).comp E.e.toLinearMap) 1 = 1 := by
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,E.unit]
    exact expand_empty _
  apply coal_eq (expand_is_coalgebra _) (E.coal.comp (expand_is_coalgebra _))
    (expand_empty _) ec
  intro w
  rw [← LinearMap.comp_apply,corestrict_expand,taylor_word]
  cases w with
  | nil => exact (E.before_nil f).symm
  | cons => rfl

theorem before_grade (hf : Graded h t f) : Graded g t (E.before f) := by
  intro w _
  apply grade_core
  have e := E.grade_at w
  apply map_mem_of_single
  intro u hu
  have he : degree h (FreeMonoid.toList u) = degree g w :=
    (Finsupp.mem_supported k _).mp e hu
  rw [← he]
  exact expand_word_grade f h t hf (FreeMonoid.toList u)

theorem before_chain (hf : (expand f).comp (insertionBar h r) =
    (insertionBar t s).comp (expand f)) :
    (expand (E.before f)).comp (insertionBar g m) =
      (insertionBar t s).comp (expand (E.before f)) := by
  rw [E.before_expansion,LinearMap.comp_assoc,E.chain,← LinearMap.comp_assoc,hf,
    LinearMap.comp_assoc]

private theorem expand_unary {U V : Type*} (t : List U → Letters k V) (v : Letters k U) :
      expand t (letter v) = letter (unary t v) := by
    have u : (expand t).comp letter = letter.comp (unary t) := by
      apply Finsupp.lhom_ext
      intro a r
      rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,map_smul,map_smul]
      congr 1
      simp [letter_single]
    exact LinearMap.congr_fun u v

theorem before_unary (x : Letters k A) :
    unary (E.before f) x = unary f (unary E.terms x) := by
  rw [← erase (unary _ _),← expand_unary,E.before_expansion,LinearMap.comp_apply,LinearEquiv.coe_coe,
    E.letter_map,expand_unary,erase]

theorem unary_layer {x : Letters k A} (hx : x ∈ Fiber k g n) :
    unary E.terms x ∈ Fiber k h n := by
  apply combination_mem
  intro a ha
  apply fiber_iff.mpr
  intro b hb
  simpa [degree,fiber_iff.mp hx a ha] using E.graded [a] (by simp) b hb

theorem before_qi (qi : LevelQuasi h t f s n) : LevelQuasi g t (E.before f) s n := by
  constructor
  · intro x hx
    rw [E.before_unary]
    exact qi.toCycle _ (E.unary_layer hx)
  · intro x hx y hy e
    rw [E.before_unary] at e
    apply E.bijective.1
    rw [map_zero]
    exact qi.reflect _ (E.unary_layer hx) y hy e
  · intro y hy cy
    obtain ⟨x,hx,z,hz,e⟩ := qi.onto _ hy cy
    exact ⟨_,E.symm.unary_layer hx,z,hz,by rw [E.before_unary];exact
      (congrArg (unary f) (E.symm.left x)).trans e⟩

end Route
#print axioms Route.before_chain
#print axioms Route.before_qi
end HigherReconstruction.Characteristic.Unfold
