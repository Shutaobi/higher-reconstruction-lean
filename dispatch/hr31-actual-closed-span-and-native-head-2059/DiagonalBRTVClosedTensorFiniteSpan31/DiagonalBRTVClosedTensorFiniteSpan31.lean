import HigherReconstruction.DiagonalKunnethSpan

/-! The existing field tensor homotopies give finite sums of actually
closed pure factors at arbitrary index and carrier universes. This
does not require a small globally chosen list of cycle representatives,
which would not cover the native dg words. -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] (C D : Cochain.{u,v} k)

structure ClosedTensorPair31 (n : ℤ) where
  atPos : Place n
  left : C.X atPos.p
  right : D.X atPos.q
  left_closed : C.d atPos.p left = 0
  right_closed : D.d atPos.q right = 0

def closedTensorTerm31 {n : ℤ} (a : ClosedTensorPair31 C D n) : space C D n :=
  pure C D a.atPos a.left a.right

theorem closedTensorTerm_closed31 {n : ℤ} (a : ClosedTensorPair31 C D n) :
    diff C D n (closedTensorTerm31 C D a) = 0 := by
  rw [closedTensorTerm31,diff_pure,a.left_closed,a.right_closed,map_zero,LinearMap.zero_apply,map_zero]
  simp [twist]

theorem projectedBoth_in_closedSpan31 (n : ℤ) (z : space C D n) :
    projR C D n (projL C D n z) ∈ Submodule.span k (Set.range (closedTensorTerm31 C D (n:=n))) := by
  induction z using induction_space C D with
  | zero =>
      rw [map_zero,map_zero]
      exact Submodule.zero_mem _
  | add x y hx hy =>
      rw [map_add,map_add]
      exact Submodule.add_mem _ hx hy
  | basic i x y =>
      rw [projL_pure,projR_pure]
      exact Submodule.subset_span
        ⟨⟨i,proj C i.p x,proj D i.q y,proj_closed C i.p x,proj_closed D i.q y⟩,rfl⟩

theorem closedTensorFiniteSpan31 (n : ℤ) (z : space C D (n+1))
    (hz : diff C D (n+1) z = 0) :
    ∃ (s : Finset (ClosedTensorPair31 C D (n+1)))
      (c : ClosedTensorPair31 C D (n+1) → k) (w : space C D n),
        (∑ i ∈ s, c i • closedTensorTerm31 C D i) + diff C D n w = z := by
  have hl := left_homotopy C D n z
  rw [hz,map_zero,add_zero] at hl
  have hp : diff C D (n+1) (projL C D (n+1) z) = 0 := by
    have h := congrArg (diff C D (n+1)) hl
    rw [map_add,dd,zero_add,hz] at h
    exact h
  have hr := right_homotopy C D n (projL C D (n+1) z)
  rw [hp,map_zero,add_zero] at hr
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (projectedBoth_in_closedSpan31 C D (n+1) z)
  have hf : (∑ i ∈ a.support, a i • closedTensorTerm31 C D i) =
      projR C D (n+1) (projL C D (n+1) z) := ha
  refine ⟨a.support,a,homL C D n z + homR C D n (projL C D (n+1) z),?_⟩
  rw [hf,map_add]
  calc
    _ = diff C D n (homL C D n z) +
      (diff C D n (homR C D n (projL C D (n+1) z)) +
        projR C D (n+1) (projL C D (n+1) z)) := by abel
    _ = z := (congrArg (fun t => diff C D n (homL C D n z) + t) hr).trans hl

#print axioms closedTensorTerm_closed31
#print axioms projectedBoth_in_closedSpan31
#print axioms closedTensorFiniteSpan31
end
end HigherReconstruction.DiagonalTensor
