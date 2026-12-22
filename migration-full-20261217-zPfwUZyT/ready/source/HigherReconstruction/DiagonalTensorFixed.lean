import HigherReconstruction.DiagonalFieldInverse
import HigherReconstruction.DiagonalTensorInduced
import HigherReconstruction.DiagonalKunnethHomotopy

/-!
# Equality on cycles of tensor factors implies equality on their total cycles

We only reduce to closed simple tensors modulo boundaries. This is
done with two contracting projections on the direct sum without
countability or finite-dimensionality hypotheses.
-/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}
    {C D E F : Cochain.{u,v} k}

open DiagonalEnriched

theorem boundary_left (i : Place (n+1)) (x : C.X i.p) (y : D.X i.q)
    (hx : x ∈ boundaries C i.p) (hy : D.d i.q y = 0) :
    pure C D i x y ∈ boundaries (total C D) (n+1) := by
  obtain ⟨j,rfl⟩ : ∃ j : Place n, i=j.l := ⟨i.prevL,i.prevL_l.symm⟩
  obtain ⟨a,rfl⟩ := (boundary_at (n:=j.p) x).mp hx
  refine (boundary_at _).mpr ⟨pure C D j a y,?_⟩
  change diff C D n (pure C D j a y) = _
  rw [diff_pure,show D.d j.q y = 0 from hy,map_zero,twist_zero,add_zero]

theorem boundary_right (i : Place (n+1)) (x : C.X i.p) (y : D.X i.q)
    (hx : C.d i.p x = 0) (hy : y ∈ boundaries D i.q) :
    pure C D i x y ∈ boundaries (total C D) (n+1) := by
  obtain ⟨j,rfl⟩ : ∃ j : Place n, i=j.r := ⟨i.prevR,i.prevR_r.symm⟩
  obtain ⟨a,rfl⟩ := (boundary_at (n:=j.q) y).mp hy
  refine (boundary_at _).mpr ⟨twist j.p (pure C D j x a),?_⟩
  change diff C D n (twist j.p (pure C D j x a)) = _
  rw [twist_map,diff_pure,show C.d j.p x = 0 from hx,map_zero,LinearMap.zero_apply,zero_add]
  unfold twist
  split <;> simp

variable (f : Chain C E) (g : Chain D F) (r : Chain E C) (s : Chain F D)
variable (hf : trivialOnH (r.comp f)) (hg : trivialOnH (s.comp g))

include hf hg in
theorem tensor_fixed_pure (i : Place (n+1)) (x : C.X i.p) (y : D.X i.q)
    (hx : C.d i.p x = 0) (hy : D.d i.q y = 0) :
    pure C D i x y ∈ fixed ((induced r s).comp (induced f g)) (n+1) := by
  have h₁ := boundary_left i _ ((s.comp g).app i.q y) ((fixed_iff _ _).mp (hf _ x hx))
    (by rw [(s.comp g).comm,hy,map_zero])
  have h₂ := boundary_right i x _ hx ((fixed_iff _ _).mp (hg _ y hy))
  rw [fixed_iff]
  change (induced r s).app _ ((induced f g).app _ (pure C D i x y)) - (show (total C D).X (n+1) from pure C D i x y) ∈ _
  rw [induced_pure,induced_pure]
  rw [map_sub,LinearMap.sub_apply] at h₁
  rw [map_sub] at h₂
  have h := (boundaries _ _).add_mem h₁ h₂
  rw [sub_add_sub_cancel] at h
  exact h

include hf hg in
theorem tensor_fixed : trivialOnH ((induced r s).comp (induced f g)) := by
  intro t u hu
  obtain ⟨n,rfl⟩ : ∃ n : ℤ,t=n+1 := ⟨t-1,by omega⟩
  change diff C D (n+1) u = 0 at hu
  have h := left_homotopy C D n u
  rw [hu,map_zero,add_zero] at h
  have hv := congrArg (diff C D (n+1)) h
  rw [map_add,dd,hu,zero_add] at hv
  have e := right_homotopy C D n (projL C D (n+1) u)
  rw [hv,map_zero,add_zero] at e
  rw [← h,← e]
  refine Submodule.add_mem _ (fixed_boundary _ _) (Submodule.add_mem _ (fixed_boundary _ _) ?_)
  clear h hv e hu
  induction u using induction_space C D with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add,map_add];exact Submodule.add_mem _ ha hb
  | basic i x y =>
    rw [projL_pure,projR_pure]
    exact tensor_fixed_pure f g r s hf hg i _ _ (proj_closed C _ _) (proj_closed D _ _)

#print axioms tensor_fixed_pure
#print axioms tensor_fixed
end
end HigherReconstruction.DiagonalTensor
