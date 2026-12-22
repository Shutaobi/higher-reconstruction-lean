import HigherReconstruction.DiagonalKunnethSpan

/-! # Closed simple tensors are spanned by the tensor frame modulo true boundaries -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}

variable {C D : Cochain.{u,v} k} {J K : ℤ → Type}
variable (x : ListOf C J) (y : ListOf D K)


theorem rightClosed (hy : y.Spans) (i : Place (n+1)) (a : J i.p) (c : D.X i.q)
    (hc : D.d i.q c = 0) :
    pure C D i (x.term i.p a) c ∈ cover (product x y) n := by
  obtain ⟨j,rfl⟩ : ∃ j : Place n, i=j.r := ⟨i.prevR,i.prevR_r.symm⟩
  obtain ⟨s,b,z,h⟩ := hy j.q c hc
  rw [← h,map_add,map_sum]
  refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (rightDiff x y j _ z (x.closed _ _))
  intro w _
  rw [map_smul]
  exact (cover (product x y) n).smul_mem (b w) (mem_cover_term (product x y) n ⟨j.r,a,w⟩)

theorem bothClosed (hx : x.Spans) (hy : y.Spans) (i : Place (n+1)) (a : C.X i.p) (c : D.X i.q)
    (ha : C.d i.p a = 0) (hc : D.d i.q c = 0) :
    pure C D i a c ∈ cover (product x y) n := by
  obtain ⟨j,rfl⟩ : ∃ j : Place n, i=j.l := ⟨i.prevL,i.prevL_l.symm⟩
  obtain ⟨s,b,z,h⟩ := hx j.p a ha
  rw [← h,map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (leftDiff x y j z c hc)
  intro w _
  rw [map_smul,LinearMap.smul_apply]
  exact (cover (product x y) n).smul_mem (b w) (rightClosed x y hy j.l w c hc)

theorem projected (hx : x.Spans) (hy : y.Spans) (u : space C D (n+1)) :
    projR C D (n+1) (projL C D (n+1) u) ∈ cover (product x y) n := by
  induction u using induction_space C D with
  | zero => rw [map_zero,map_zero];exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add,map_add];exact Submodule.add_mem _ ha hb
  | basic i a c =>
    rw [projL_pure,projR_pure]
    exact bothClosed x y hx hy i _ _ (proj_closed C _ _) (proj_closed D _ _)

#print axioms bothClosed
#print axioms projected
end
end HigherReconstruction.DiagonalTensor
