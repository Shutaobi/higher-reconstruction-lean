import HigherReconstruction.LVProduct
import HigherReconstruction.LVValues

/-!
# Completed Γ carried to a bouquet on precisely the original arrows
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
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) [Unique I]
open Ordinary
namespace Vertex



variable [Fintype J] {W : Series k J} (G : Gamma q W)

def image : Gamma (bouquet J) W where
  gr := gr q G
  ambient := Carry.ambient (move q k) G.ambient (direct q G)
  degree := support_iff q G
  one := by
    intro p
    apply (G.one (paths q p)).trans
    change (if p.arrows.map (letters I J) = [] then (1:k) else 0) = _
    simp
  product := by
    intro x y
    obtain ⟨x,rfl⟩ := (move q k).surjective x
    obtain ⟨y,rfl⟩ := (move q k).surjective y
    apply (Carry.mul_apply (move q k) G.ambient x y).trans
    rw [G.product,product]
  normal := normal q G.normal
  continuous := rows q G
  d_vertex := by
    intro i
    rw [← single q k default]
    exact (Carry.conjugate_apply (move q k) G.gr.d _).trans
      ((congrArg (move q k) (G.d_vertex default)).trans (map_zero _))
  d_original := by
    intro x
    rw [← single q k (q.src x)]
    exact (Carry.conjugate_apply (move q k) G.gr.d _).trans
      ((congrArg (move q k) (G.d_original x)).trans (map_zero _))
  d_reverse := by
    intro x
    rw [← single q k (q.dst x)]
    exact (Carry.conjugate_apply (move q k) G.gr.d _).trans
      ((congrArg (move q k) (G.d_reverse x)).trans (gradient_eq q W x))
  d_time := by
    intro i
    rw [← single q k default]
    exact (Carry.conjugate_apply (move q k) G.gr.d _).trans
      ((congrArg (move q k) (G.d_time default)).trans (bracket_eq q k default i _))

def reindex : DG.Arrow G.dg (image q G).dg :=
  Carry.arrow (move q k) G.ambient (direct q G)

#print axioms image
#print axioms reindex
end Vertex
end HigherReconstruction.PCDual.GZ

