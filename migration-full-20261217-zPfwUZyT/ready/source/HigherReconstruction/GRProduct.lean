import HigherReconstruction.GRPaths

/-!
# Exact convolution on the reindexed admissible paths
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
def convolution (x y : r.Path → k) (p : r.Path) : k :=
  CompletedPathProduct.mul r (full r x) (full r y) p.start p.arrows

theorem map_cuts (j : J' → J) (f : List J → List J → k) (w : List J') :
    sumCuts f (w.map j) = sumCuts (fun l t => f (l.map j) (t.map j)) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,sumCuts,sumCuts,ih]
    rfl

namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem value_full (x : q.Miss e → k) (v : I') (w : List J') :
    Path.coeff q e x (L.v v) (w.map L.a) = full r (L.transport k x) v w := by
  by_cases h : r.Composable v w
  · rw [Path.coeff,dif_pos ⟨(L.composable _ _).mpr h,L.avoids v w⟩,full,dif_pos h]
    rfl
  · rw [Path.coeff,dif_neg (fun hn => h ((L.composable _ _).mp hn.1)),full,dif_neg h]

theorem multiplicative (x y : q.Miss e → k) :
    L.transport k (Path.prod q e x y) =
    convolution r (L.transport k x) (L.transport k y) := by
  funext p
  change CompletedPathProduct.mul q _ _ (L.v p.start) (p.arrows.map L.a) = _
  rw [convolution,CompletedPathProduct.mul,CompletedPathProduct.mul,map_cuts]
  exact sumCuts_congr _ (fun l t _ => by rw [L.finish_eq,L.value_full,L.value_full])

#print axioms map_cuts
#print axioms multiplicative
end Relabel
end HigherReconstruction.PCDual.GZ
