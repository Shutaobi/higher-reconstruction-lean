import HigherReconstruction.QDFirst

/-!
# Tests representing the quotient are exactly the paths avoiding e

These statements concern the full continuous dual, not just a
finite path jet. The projector is the complement of first-visit
deconcatenation followed by concatenation.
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


theorem right_edge (x y : V) : M.join (x⊗ₜ[k]D.ed.f y) = M.join (x⊗ₜ[k]y) := by
  have h : M.join.comp (TensorProduct.map LinearMap.id D.ed.f) = M.join := by
    apply M.tensor_ext
    intro v s w t
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,M.t_left]
    split
    · rfl
    · rename_i hn
      rw [TensorProduct.tmul_zero,map_zero,M.join_t,if_neg (fun he => hn he.2)]
  have he := LinearMap.congr_fun h (x⊗ₜ[k]y)
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply] at he
  exact he

theorem join_proj (z : V ⊗[k] V) :
    M.gate.md (TensorProduct.map D.l.proj.f D.r.proj.f z) = M.join z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    rw [TensorProduct.map_tmul,M.gate.md_val]
    change M.join (D.de.f x⊗ₜ[k]D.ed.f y) = _
    rw [M.left,M.right_edge]

def mask : Module.End k V := LinearMap.id - M.join.comp D.p.f

theorem mask_t (v : I) (s : List J) :
    M.mask (M.t v s) = if Hit q e v s then 0 else M.t v s := by
  rw [mask,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,M.first_join]
  split <;> simp

theorem mask_fix (x : V) (h : x ∈ D.cuts.ground) : M.mask x = x := by
  have hx : (Edge.lead D.l.U.data D.r.U.data).e (D.cuts.d.f x) = 0 := h
  have hc : D.cuts.d.f x = 0 := by
    rw [← Edge.lead_inv D.l.U.data D.r.U.data (D.cuts.d.f x),hx,map_zero]
  rw [mask,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,← M.join_proj]
  change x - M.gate.md (D.cuts.d.f x) = x
  rw [hc,map_zero,sub_zero]

theorem miss_ground (v : I) (s : List J) (h : ¬Hit q e v s) :
    M.t v s ∈ D.cuts.ground := by
  change (Edge.lead D.l.U.data D.r.U.data).e
    (TensorProduct.map D.l.proj.f D.r.proj.f (D.p.f (M.t v s))) = 0
  rw [M.t_split,map_cuts,sumCuts_congr (g:=fun _ _ => 0) s,sumCuts_zero,map_zero]
  intro l r hl
  have he : D.l.proj.f (M.t v l) = 0 := by
    apply Subtype.ext
    change D.de.f (M.t v l) = 0
    rw [M.t_right,if_neg (no_end q e v s h l r hl)]
  rw [TensorProduct.map_tmul,he,TensorProduct.zero_tmul]

theorem mask_ground (x : V) : M.mask x ∈ D.cuts.ground := by
  have h : (D.cuts.next 0).e.comp M.mask = 0 := by
    apply M.test_ext
    intro v s
    rw [LinearMap.comp_apply,LinearMap.zero_apply]
    erw [M.mask_t v s]
    split
    · rw [map_zero]
    · exact M.miss_ground _ _ (by assumption)
  exact LinearMap.congr_fun h x

def keep : V →ₗ[k] D.cuts.ground := M.mask.codRestrict _ M.mask_ground

theorem keep_fix (x : D.cuts.ground) : M.keep x.val = x :=
  Subtype.ext (M.mask_fix x.val x.property)

#print axioms keep_fix
#print axioms mask_ground
end Model
end HigherReconstruction.PCDual.Path
