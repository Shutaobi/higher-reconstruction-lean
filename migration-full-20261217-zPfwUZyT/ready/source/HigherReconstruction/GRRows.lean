import HigherReconstruction.GRPaths

/-!
# Row continuity under reindexing and projections to degree slices
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')
open Ordinary

namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem rows_transfer (d : Module.End k (q.Miss e → k)) (h : Rows d)
    (g : Module.End k (r.Path → k)) (ht : ∀ x, g (L.transport k x) = L.transport k (d x)) :
    Rows g := by
  intro p
  obtain ⟨s,hs⟩ := h (L.paths p)
  refine ⟨s.image L.paths.symm,?_⟩
  intro x y he
  obtain ⟨x,rfl⟩ := (L.transport k).surjective x
  obtain ⟨y,rfl⟩ := (L.transport k).surjective y
  rw [ht,ht]
  apply hs x y
  intro z hz
  have he' := he _ (Finset.mem_image_of_mem L.paths.symm hz)
  change x (L.paths (L.paths.symm z)) = y (L.paths (L.paths.symm z)) at he'
  rwa [L.paths.apply_symm_apply] at he'
end Relabel

def slice (k : Type u) [Field k] (n : ℤ) : Module.End k (q.Path → k) :=
  LinearMap.pi (fun p => if -(wordDegree q p.arrows:ℤ) = n then LinearMap.proj p else 0)

theorem internal (G : Grading k (q.Path → k))
    (ht : ∀ x n, x ∈ G.C n ↔ ∀ p, -(wordDegree q p.arrows:ℤ) ≠ n → x p = 0) :
    DirectSum.IsInternal (part G) := by
  apply ind_of_separation
  intro n
  refine ⟨slice q k n,?_,?_⟩
  · intro x hx
    funext p
    by_cases h : -(wordDegree q p.arrows:ℤ) = n
    · simp [slice,h]
    · simp [slice,h,(ht _ _).mp hx p h]
  · intro m hm x hx
    funext p
    by_cases h : -(wordDegree q p.arrows:ℤ) = n
    · simp [slice,h,(ht _ _).mp hx p (by omega)]
    · simp [slice,h]

#print axioms Relabel.rows_transfer
#print axioms internal
end HigherReconstruction.PCDual.GZ
