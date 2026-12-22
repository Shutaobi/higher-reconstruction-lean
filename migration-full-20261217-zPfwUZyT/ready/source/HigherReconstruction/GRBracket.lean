import HigherReconstruction.GRGamma
import HigherReconstruction.GRCopy

/-!
# Signed commutator under reindexing, including original loops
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
namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem copy_term (x : J') (i : I') :
    copy k L.paired (momentTerm r k i x) = momentTerm q k (L.v i) (L.a x) := by
  unfold momentTerm
  simp only [L.src,L.dst,L.vinj.eq_iff,map_sub]
  by_cases hs : r.src x = i <;> by_cases ht : r.dst x = i <;>
    simp [hs,ht,copy_word,paired]

theorem copy_moment [Fintype J] [Fintype J'] (i : I') :
    copy k L.paired (moment r k i Finset.univ) =
      moment q k (L.v i) (Finset.univ.filter (survives q e)) := by
  rw [moment,moment,map_sum]
  refine Finset.sum_bij (fun x _ => L.a x) ?_ ?_ ?_ ?_
  · exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,L.arrow x⟩
  · exact fun _ _ _ _ he => L.ainj he
  · intro a ha
    obtain ⟨x,hx⟩ := (L.arange _).mp (Finset.mem_filter.mp ha).2
    exact ⟨x,Finset.mem_univ _,hx⟩
  · exact fun x _ => L.copy_term x i

#print axioms copy_term
#print axioms copy_moment
end Relabel
end HigherReconstruction.PCDual.GZ
