import HigherReconstruction.GRRead
import HigherReconstruction.GRSeries
import HigherReconstruction.GRBracket

/-!
# The reduced generator equations written directly on the smaller alphabet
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

theorem gradient_small {W : Series k J} (h : Normal q W) (a : J') (p : (gamma r).Path) :
    gradient q (cut q e W) (L.a a) (L.graded.forward p).val =
      gradient r (L.potential h) a p := by
  unfold gradient
  change (if L.v p.start = q.dst (L.a a) then read original
    (fun w => dCyc (fun _ => 1) (L.a a) (cut q e W) w.length w)
      (p.arrows.map L.letter) else 0) = _
  simp only [L.dst,L.vinj.eq_iff]
  split
  · apply read_naturality original original L.a L.letter
      (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
      (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
      L.letter_orig L.original_range
    intro w
    rw [List.length_map,dCyc,dCyc,←L.push_deriv h,copy_value L.ainj]
  · rfl

theorem bracket_small [Fintype J] [Fintype J'] (i : I') (p : (gamma r).Path) :
    bracket q k (Finset.univ.filter (survives q e)) (L.v i) (L.graded.forward p).val =
      bracket r k Finset.univ i p := by
  unfold bracket
  change (if L.v p.start = L.v i then read double
    (moment q k (L.v i) (Finset.univ.filter (survives q e)))
      (p.arrows.map L.letter) else 0) = _
  simp only [L.vinj.eq_iff]
  split
  · apply read_naturality double double L.paired L.letter
      (fun _ _ h => Sum.inl.inj h) (fun _ _ h => Sum.inl.inj h)
      (fun _ => rfl) L.paired_range
    intro w
    rw [←L.copy_moment,copy_value L.paired_injective]
  · rfl

#print axioms gradient_small
#print axioms bracket_small
end Relabel
end HigherReconstruction.PCDual.GZ
