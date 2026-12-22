import HigherReconstruction.QDJoin

/-!
# The first-visit identities hold for the full completed path algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)

namespace Model
variable {q e} (M : Model q e D)


theorem first_join (v : I) (s : List J) :
    M.join (D.p.f (M.t v s)) = if Hit q e v s then M.t v s else 0 := by
  rw [M.t_split,map_cuts,← first_count]
  apply sumCuts_congr
  intro l r hl
  rw [M.join_t,hl]
  by_cases h : First q e v l
  · rw [if_pos h,if_pos ⟨h,h.1⟩]
  · rw [if_neg h,if_neg (fun he => h he.1)]

theorem first (x : V) : D.de.f (M.join (D.p.f x)) = D.de.f x := by
  have h : D.de.f.comp (M.join.comp D.p.f) = D.de.f := by
    apply M.test_ext
    intro v s
    rw [LinearMap.comp_apply,LinearMap.comp_apply,M.first_join]
    by_cases h : Hit q e v s
    · rw [if_pos h]
    · rw [if_neg h,map_zero,M.t_right,if_neg (fun he => h (hit_finish _ _ _ _ he))]
  exact LinearMap.congr_fun h _

theorem cut_left (v : I) (s : List J) :
    tailMap D.de.f V (D.p.f (M.t v s)) =
      sumCuts (fun l r => D.de.f (M.t v l) ⊗ₜ[k] M.t (finish q v l) r) s := by
  rw [M.t_split,map_cuts]
  apply sumCuts_congr
  intro l r _
  rw [tail_pure]

theorem cut_right (v : I) (s : List J) (w : I) (t : List J) :
    tailMap D.de.f V (tailMap M.join V (nest (M.t v s) (D.p.f (M.t w t)))) =
    sumCuts (fun l r =>
      D.de.f (M.join (M.t v s⊗ₜ[k] M.t w l)) ⊗ₜ[k] M.t (finish q w l) r) t := by
  rw [M.t_split,map_cuts,map_cuts,map_cuts]
  apply sumCuts_congr
  intro l r _
  rw [nest_pure,tail_pure,tail_pure]

theorem local_test (v : I) (s : List J) (w : I) (t : List J) :
    tailMap D.de.f V (D.p.f (M.join (M.t v s⊗ₜ[k]M.t w t))) =
    tailMap D.de.f V (tailMap M.join V (nest (M.t v s) (D.p.f (M.t w t)))) := by
  rw [M.join_t,M.cut_right]
  by_cases h : First q e v s ∧ w=e
  · rw [if_pos h,M.cut_left,skip q e v s t h.1]
    · apply sumCuts_congr
      intro l r _
      rw [M.t_right,finish_append,h.1.1,M.join_t,if_pos h]
      have hw : finish q e l = finish q w l := by rw [h.2]
      rw [M.t_right,finish_append,h.1.1,hw]
    · intro l r hn
      rw [M.t_right,if_neg hn,TensorProduct.zero_tmul]
  · rw [if_neg h,map_zero,map_zero]
    symm
    rw [sumCuts_congr (g:=fun _ _ => 0) t,sumCuts_zero]
    intro l r _
    rw [M.join_t,if_neg h,map_zero,TensorProduct.zero_tmul]

theorem localCut (x y : V) : tailMap D.de.f V (D.p.f (M.join (x⊗ₜ[k]y))) =
    tailMap D.de.f V (tailMap M.join V (nest x (D.p.f y))) := by
  let rhs := (TensorProduct.assoc k V V V).symm.toLinearMap.comp
    (TensorProduct.map LinearMap.id D.p.f)
  have hr (x y : V) : rhs (x⊗ₜ[k]y) = nest x (D.p.f y) := by
    unfold rhs;rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply];rfl
  have he : (tailMap D.de.f V).comp (D.p.f.comp M.join) = (tailMap D.de.f V).comp ((tailMap M.join V).comp rhs) := by
    apply M.tensor_ext
    intro v s w t
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,hr]
    exact M.local_test v s w t
  rw [← hr]
  exact LinearMap.congr_fun he _

def gate : D.Gate :=
  ⟨M.join,M.even,M.left,M.right,M.first,M.localCut⟩

include M
theorem quasi : QuasiIso D.cuts.project := M.gate.quasi

#print axioms first_join
#print axioms localCut
#print axioms quasi
end Model
end HigherReconstruction.PCDual.Path

