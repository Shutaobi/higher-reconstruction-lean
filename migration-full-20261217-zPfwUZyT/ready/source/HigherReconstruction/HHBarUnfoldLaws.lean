import HigherReconstruction.HHBarUnfoldDetect
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! All composite and inverse laws are equations of the *full* maps on
words, not only identities on the coefficient of one output letter. -/

variable {t : C → ℤ} {f : List A → Letters k B} {a : List B → Letters k C}
    {b : List A → Letters k C} {m : List A → Letters k A} {r : List B → Letters k B}

theorem Parity.square (hm : Parity g g 1 m) (d : Bool)
    (sq : (insertionBar g m).comp (insertionBar g m) = 0) :
    (insertionBar (wt d g) (lift d g g 1 m)).comp
      (insertionBar (wt d g) (lift d g g 1 m)) = 0 := by
  have hs := (hm.form d).square
  apply hs.2.detect rfl (signOp_one _ _)
  apply ext_word
  intro w
  have e := LinearMap.congr_fun sq (collapse d g (word w))
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at e
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← map_zero corestrict]
  apply core_eq (hs.1 w) (Submodule.zero_mem _)
  rw [LinearMap.comp_apply, hm.collapse_insert, hm.collapse_insert, e, map_zero]

theorem Parity.chain (hf : Parity g h 0 f) (hm : Parity g g 1 m)
    (hr : Parity h h 1 r) (d : Bool)
    (e : (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f)) :
    (expand (lift d g h 0 f)).comp (insertionBar (wt d g) (lift d g g 1 m)) =
      (insertionBar (wt d h) (lift d h h 1 r)).comp (expand (lift d g h 0 f)) := by
  symm
  apply (corestrict_defect_iff _ _ _ (hf.grade d) (insertion_odd _ _) (insertion_odd _ _)).mp
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, defect, LinearMap.sub_apply, map_sub, LinearMap.zero_apply,
    sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply]
  apply core_eq ((hr.form d).grade (hf.expand_grade d (word_grade _ w)))
    (hf.expand_grade d ((hm.form d).1 w))
  rw [hr.collapse_insert, hf.collapse_expand, hf.collapse_expand, hm.collapse_insert]
  exact (LinearMap.congr_fun e _).symm

theorem Parity.comp (hf : Parity g h 0 f) (ha : Parity h t 0 a) (hb : Parity g t 0 b)
    (d : Bool) (e : (expand a).comp (expand f) = expand b) :
    (expand (lift d h t 0 a)).comp (expand (lift d g h 0 f)) =
      expand (lift d g t 0 b) := by
  have cf : Coal (expand (lift d g h 0 f)) := expand_is_coalgebra _
  have ca : Coal (expand (lift d h t 0 a)) := expand_is_coalgebra _
  have cb : Coal (expand (lift d g t 0 b)) := expand_is_coalgebra _
  apply coal_eq (cf.comp ca) cb _ (expand_empty _)
  · intro w
    apply core_eq (ha.expand_grade d (hf.expand_grade d (word_grade _ w)))
      (hb.expand_grade d (word_grade _ w))
    rw [ha.collapse_expand, hf.collapse_expand, hb.collapse_expand]
    exact LinearMap.congr_fun e _
  · rw [LinearMap.comp_apply, show expand (lift d g h 0 f) 1 = 1 from expand_empty _]
    exact expand_empty _

theorem Parity.left {a : List B → Letters k A} (hf : Parity g h 0 f)
    (ha : Parity h g 0 a) (d : Bool) (e : (expand a).comp (expand f) = LinearMap.id) :
    (expand (lift d h g 0 a)).comp (expand (lift d g h 0 f)) = LinearMap.id := by
  have cf : Coal (expand (lift d g h 0 f)) := expand_is_coalgebra _
  have ca : Coal (expand (lift d h g 0 a)) := expand_is_coalgebra _
  apply coal_eq (cf.comp ca) id_coal _ rfl
  · intro w
    apply core_eq (ha.expand_grade d (hf.expand_grade d (word_grade _ w))) (word_grade _ w)
    rw [ha.collapse_expand, hf.collapse_expand]
    exact LinearMap.congr_fun e _
  · rw [LinearMap.comp_apply, show expand (lift d g h 0 f) 1 = 1 from expand_empty _]
    exact expand_empty _

#print axioms Parity.square
#print axioms Parity.chain
#print axioms Parity.comp
#print axioms Parity.left
end HigherReconstruction.Characteristic.Unfold
