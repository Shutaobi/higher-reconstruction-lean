import HigherReconstruction.HHPrimitiveReindex

/-!
# §4: canonical minimal P_{−q−1}E and its projection window

The model is literally supported on the subtype of retained letters.
Its binary product, differential, and unit are not independent hypotheses.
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
variable (M : Model k A R) (min : ∀ a, M.m [a] = 0) (h : q ≤ -1)

def unit : Index M.g q := ⟨M.u,by rw [M.unitGrade]; exact h⟩

include h in
theorem proj_clip (x : Letters k A) :
    M.proj (raw k M.g q (clip k M.g q x)) = M.proj x := by
  rw [show raw k M.g q (clip k M.g q x) = letterCut M.g q x from
    LinearMap.congr_fun (raw_clip M.g q) x]
  have e : M.proj.comp (letterCut M.g q) = M.proj := by
    apply Finsupp.lhom_ext
    intro a r
    rw [LinearMap.comp_apply]
    by_cases keep : q ≤ M.g a
    · rw [letterCut_fixed _ _ _ (fun b hb => by
        obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a r).mp hb
        exact keep)]
    · rw [letterCut_killed _ _ _ (fun b hb => by
        obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a r).mp hb
        exact lt_of_not_ge keep),map_zero,M.proj_kill _ (fun b hb => by
          obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a r).mp hb
          omega)]
  exact LinearMap.congr_fun e x

theorem ops_grade (w : List (Index M.g q)) (hw : w ≠ [])
    (a : Index M.g q) (ha : a ∈ (ops M q w).support) :
    grade M.g q a = degree (grade M.g q) w + 1 := by
  have nz := Finsupp.mem_support_iff.mp ha
  rw [ops,clip_eval] at nz
  rw [← degree_map]
  exact M.grade _ (fun eq => hw (List.map_eq_nil_iff.mp eq)) a.val (Finsupp.mem_support_iff.mpr nz)

include min in
theorem ops_min (a : Index M.g q) : ops M q [a] = 0 := by
  simp only [ops,List.map_singleton,min,map_zero]

def model : Model k (Index M.g q) R where
  g := grade M.g q
  u := unit M h
  m := ops M q
  proj := M.proj.comp (raw k M.g q)
  nonpos a := M.nonpos a.val
  grade := ops_grade M
  unitGrade := M.unitGrade
  unitUnary := ops_min M min _
  unitLeft a := by
    change clip k M.g q (M.m [M.u,a.val]) = -Finsupp.single a 1
    rw [M.unitLeft,map_neg,clip_single _ _ _ a.property]
  unitRight a := by
    change clip k M.g q (M.m [a.val,M.u]) = koszulSign k (M.g a.val) • Finsupp.single a 1
    rw [M.unitRight,map_smul,clip_single _ _ _ a.property]
  unitHigher w hu hn := by
    have hm : M.u ∈ w.map Subtype.val := List.mem_map.mpr ⟨_,hu,rfl⟩
    rw [ops,M.unitHigher _ hm (by simpa using hn),map_zero]
  projUnit := by rw [LinearMap.comp_apply,raw_single]; exact M.projUnit
  projGrade a ha := by rw [LinearMap.comp_apply,raw_single]; exact M.projGrade _ ha
  projUnary a := by rw [ops_min M min,map_zero]
  projPair a b ha hb := by
    rw [LinearMap.comp_apply,ops,proj_clip M h,LinearMap.comp_apply,LinearMap.comp_apply,
      raw_single,raw_single]
    exact M.projPair _ _ ha hb
  square := square M q min

def projection : Transition M (model M min h) where
  f := down k M.g q
  grade := down_grade M.g q
  strict := straight_strict (clip k M.g q) (clip_single M.g q _ (unit M h).property _)
  id0 a _ := proj_clip M h (Finsupp.single a 1)
  amap := down_chain M q min

def window : Window M (model M min h) q where
  proj := projection M min h
  j := up k M.g q
  gr := up_grade M.g q
  st := straight_strict (raw k M.g q) (raw_single M.g q (unit M h) _)
  pj := down_up M.g q
  jp := up_down M.g q

theorem bottom (b : Index M.g q) : q ≤ (model M min h).g b := b.property

theorem minimal (b : Index M.g q) : (model M min h).m [b] = 0 := ops_min M min b

theorem proj_onto (onto : Function.Surjective M.proj) :
    Function.Surjective (model M min h).proj := by
  intro r
  obtain ⟨x,rfl⟩ := onto r
  exact ⟨clip k M.g q x,proj_clip M h x⟩

#print axioms proj_clip
#print axioms model
#print axioms window
#print axioms proj_onto
end Cut
end HigherReconstruction.HHPrimitive

