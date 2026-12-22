import HigherReconstruction.DiagonalWalkTheory

/-! Cancellation of the actual graph right restriction on an explicit
middle cocycle. The two equalities are literal cochain restrictions,
through the same named graph FullMaps used by Theory.trace. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch.Theory
open Table.Walk (Cycle)
universe u v w r
variable {k : Type u} [Field k] {C D S : Category.{u,v,w} k}

theorem trace_forward_of_matchingWords21 (P : Theory.{u,v,w,r} k) (F : QuasiEquivalence C D)
    (m : Cycle (Hoch.gluing F).dg 0) (l : Cycle C.dg 0) (j : Cycle D.dg 0)
    (hₗ : Cycle.restrict (left_total F.toEmbedding) m = l)
    (hᵣ : Cycle.restrict (right_total F.toEmbedding) m = j) :
    ((P.trace (.forward F)).result.op.run (-1)) ((P.atCat D).cls j) = (P.atCat C).cls l := by
  let L := P.restrict (C:=C) (D:=Hoch.gluing F) (Table.Graph.left F.toEmbedding) (left_total _)
  let R := P.restrict (C:=D) (D:=Hoch.gluing F) (Table.Graph.right F.toEmbedding) (right_total _)
  let x := (P.atCat (Hoch.gluing F)).cls m
  have hL : L.run.run (-1) x = (P.atCat C).cls l :=
    (L.induces m).trans (congrArg (P.atCat C).cls hₗ)
  have hR : R.run.run (-1) x = (P.atCat D).cls j :=
    (R.induces m).trans (congrArg (P.atCat D).cls hᵣ)
  change L.run.run (-1) ((R.run.inv (P.qR F)).run (-1) ((P.atCat D).cls j)) = _
  rw [← hR,R.run.inv_after]
  exact hL

theorem trace_cancel_same_right21 (P : Theory.{u,v,w,r} k)
    (e : Route C D) (q : Route D S) (n : ℤ) (x : (P.atCat D).groups.X n) :
    ((P.trace ((e.trans q).trans q.symm)).result.op.run n) x =
      ((P.trace e).result.op.run n) x := by
  let t := (P.trace q).result
  change ((P.trace e).result.op.run n) (t.op.run n ((t.op.inv t.bij).run n x)) = _
  rw [t.op.after_inv]

#print axioms trace_forward_of_matchingWords21
#print axioms trace_cancel_same_right21
end HigherReconstruction.PointRecovery.Morita.Hoch.Theory
end
