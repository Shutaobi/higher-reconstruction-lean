import HigherReconstruction.HRMarkedGraphSeamPrism

/-!
# The literal prism's empty value is the actual head homotopy

This identifies the already constructed seam prism with the genuine
witness in the original graph equation on the empty word. It is a
coefficient equality with an exhibited witness, not merely a
statement that the difference belongs to a boundary submodule.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

theorem audit_graph_prism_empty_head_homotopy (c : Walk.Cycle (glue F) 0) (x : S) :
    (M.hom (F.obj x) (F.obj x)).d (-1) (auditSeamPrism F c.terms (.nil x) (-1)) =
      F.push x x 0 (head c.terms (.inl x))-head c.terms (.inr (F.obj x)) := by
  rw [show auditSeamPrism F c.terms (.nil x) (-1) =
      -c.terms (.cons (seam F x).val (.nil (.inr (F.obj x)))) (n:=-1) rfl from
        audit_seam_prism_empty F c.terms x]
  have H := c.homotopy (seam F x)
  rw [c.unary_eq] at H
  change (M.hom (F.obj x) (F.obj x)).d (-1)
      (-c.terms (.cons (seam F x).val (.nil (.inr (F.obj x)))) (n:=-1) rfl) =
    M.m (zero_add 0) (F.push x x 0 (head c.terms (.inl x))) (M.id (F.obj x)) -
      M.m (zero_add 0) (M.id (F.obj x)) (head c.terms (.inr (F.obj x))) at H
  have e : M.m (zero_add 0) (F.push x x 0 (head c.terms (.inl x))) (M.id (F.obj x)) =
      F.push x x 0 (head c.terms (.inl x)) := (M.unit _).2
  rw [e,(M.unit (head c.terms (.inr (F.obj x)))).1] at H
  exact H

#print axioms audit_graph_prism_empty_head_homotopy
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
