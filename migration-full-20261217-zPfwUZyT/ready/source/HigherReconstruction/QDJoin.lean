import HigherReconstruction.QDModel

/-!
# Joining precisely at the first visit

The extra degeneracy on the original path tests is linear, including
on empty paths at e. It is zero when the prefix ends at a later visit.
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

def join : V ⊗[k] V →ₗ[k] V :=
  (M.b.tensorProduct M.b).constr k (fun p =>
    if First q e p.1.start p.1.arrows ∧ p.2.start=e
    then M.t p.1.start (p.1.arrows ++ p.2.arrows) else 0)

theorem join_t (v : I) (s : List J) (w : I) (t : List J) :
    M.join (M.t v s ⊗ₜ[k] M.t w t) =
      if First q e v s ∧ w=e then M.t v (s++t) else 0 := by
  by_cases hs : q.Composable v s
  · by_cases ht : q.Composable w t
    · rw [M.valid v s hs,M.valid w t ht,←Module.Basis.tensorProduct_apply,
        join,Module.Basis.constr_basis]
    · rw [M.invalid w t ht,TensorProduct.tmul_zero,map_zero]
      split
      · rename_i h
        have hv : ¬q.Composable v (s++t) :=
          fun H => ht ((h.1.1.trans h.2.symm) ▸ ((composable_append q v s t).mp H).2)
        rw [M.invalid _ _ hv]
      · rfl
  · have hv : ¬q.Composable v (s++t) :=
      fun H => hs ((composable_append q v s t).mp H).1
    rw [M.invalid v s hs,TensorProduct.zero_tmul,map_zero,M.invalid v _ hv,ite_self]

theorem t_sign (v : I) (s : List J) : A.sign (M.t v s) =
    Discrete.parity k (-(wordDegree q s:ℤ)) • M.t v s := A.sign_on (M.t_grade v s)

include M in
theorem test_ext {f g : V →ₗ[k] X} (h : ∀ v s, f (M.t v s) = g (M.t v s)) : f = g := by
  apply M.b.ext
  intro p
  have q := h p.start p.arrows
  rw [M.valid _ _ p.valid] at q
  exact q

include M in
theorem tensor_ext {f g : V ⊗[k] V →ₗ[k] X}
    (h : ∀ v s w t, f (M.t v s ⊗ₜ[k] M.t w t) = g (M.t v s ⊗ₜ[k] M.t w t)) :
    f = g := by
  apply (M.b.tensorProduct M.b).ext
  rintro ⟨p,r⟩
  have he := h p.start p.arrows r.start r.arrows
  rw [M.valid _ _ p.valid,M.valid _ _ r.valid] at he
  rw [Module.Basis.tensorProduct_apply]
  exact he

theorem even : Edge.EvenMerge A A M.join := by
  have h : M.join.comp (TensorProduct.map A.sign A.sign) = A.sign.comp M.join := by
    apply M.tensor_ext
    intro v s w t
    rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
      M.t_sign,M.t_sign,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,map_smul,
      map_smul,smul_smul,M.join_t]
    split
    · rw [M.t_sign,degree_append, Nat.cast_add,neg_add,Discrete.parity_add k (by omega) (by omega)]
    · rw [map_zero,smul_zero]
  intro x y
  have he := LinearMap.congr_fun h (x⊗ₜ[k]y)
  rw [LinearMap.comp_apply,TensorProduct.map_tmul] at he
  exact he

theorem left (x y : V) : M.join (D.de.f x⊗ₜ[k]y) = M.join (x⊗ₜ[k]y) := by
  have h : M.join.comp (TensorProduct.map D.de.f LinearMap.id) = M.join := by
    apply M.tensor_ext
    intro v s w t
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,M.t_right]
    split
    · rfl
    · rename_i hn
      rw [TensorProduct.zero_tmul,map_zero,M.join_t,if_neg (fun he => hn he.1.1)]
  have he := LinearMap.congr_fun h (x⊗ₜ[k]y)
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply] at he
  exact he

theorem right (x y : V) : M.join (x⊗ₜ[k]D.ede.f y) = D.de.f (M.join (x⊗ₜ[k]y)) := by
  have h : M.join.comp (TensorProduct.map LinearMap.id D.ede.f) = D.de.f.comp M.join := by
    apply M.tensor_ext
    intro v s w t
    rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
      M.t_both,M.join_t]
    by_cases hw : w=e
    · subst w
      by_cases hs : First q e v s
      · by_cases ht : finish q e t=e
        · rw [if_pos ⟨rfl,ht⟩,M.join_t,if_pos ⟨hs,rfl⟩,M.t_right,finish_append,hs.1,if_pos ht]
        · rw [if_neg (fun h => ht h.2),TensorProduct.tmul_zero,map_zero,if_pos ⟨hs,rfl⟩,
            M.t_right,finish_append,hs.1,if_neg ht]
      · by_cases ht : finish q e t=e
        · rw [if_pos ⟨rfl,ht⟩,M.join_t,if_neg (fun h => hs h.1),map_zero]
        · rw [if_neg (fun h => ht h.2),TensorProduct.tmul_zero,map_zero,
            if_neg (fun h => hs h.1),map_zero]
    · rw [if_neg (fun h => hw h.1),TensorProduct.tmul_zero,map_zero,
        if_neg (fun h => hw h.2),map_zero]
  have he := LinearMap.congr_fun h (x⊗ₜ[k]y)
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply] at he
  exact he

#print axioms even
#print axioms left
#print axioms right
end Model
end HigherReconstruction.PCDual.Path

