import HigherReconstruction.DiagonalKunnethClosed

/-!
# Künneth spanning over k is proved, not an external postulate

Both contracting maps are defined on the anti-diagonal direct sum
and the argument works without boundedness conditions on either factor.
-/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}

variable {C D : Cochain.{u,v} k} {J K : ℤ → Type}
variable (x : ListOf C J) (y : ListOf D K)


theorem kunnethSpans (hx : x.Spans) (hy : y.Spans) : (product x y).Spans := by
  apply spans_of_cover
  intro n u hu
  change diff C D (n+1) u = 0 at hu
  have h := left_homotopy C D n u
  rw [hu,map_zero,add_zero] at h
  have hv := congrArg (diff C D (n+1)) h
  rw [map_add,dd,hu,zero_add] at hv
  have e := right_homotopy C D n (projL C D (n+1) u)
  rw [hv,map_zero,add_zero] at e
  rw [← h,← e]
  exact Submodule.add_mem _ (mem_cover_diff _ n _) (Submodule.add_mem _ (mem_cover_diff _ n _)
    (projected x y hx hy u))

theorem fieldKunneth (k : Type u) [Field k] : FieldKunneth.{u,v} k :=
  fun x y hx hy => kunnethSpans x y hx hy

#print axioms kunnethSpans
#print axioms fieldKunneth
end
end HigherReconstruction.DiagonalTensor
