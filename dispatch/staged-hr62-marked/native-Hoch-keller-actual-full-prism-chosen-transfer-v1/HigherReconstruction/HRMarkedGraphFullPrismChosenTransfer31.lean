import HigherReconstruction.HRMarkedGraphFullPrismCohomologous31

/-! The comparison is the actual left restriction after the inverse
of the actual right restriction, tested on every degree-zero class. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch.Model
open Table.Walk Table.Graph
universe u v w s r t z
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  (q : Total F)
  {P : Model.{u,v,w,r} L} {Q : Model.{u,v,s,t} M}
  {B : Model.{u,v,max w s,z} (glue F)}
  (l : FullMap (left F) (left_total F) P B)
  (j : FullMap (right F) (right_total F) Q B)
  (direct : FullMap F q P Q)

theorem auditFullPrism_chosenClass31 (c : Cycle (glue F) 0) :
    l.run.run (-1) (B.cls c) =
      direct.run.run (-1) (j.run.run (-1) (B.cls c)) := by
  rw [l.induces c,j.induces c,direct.induces (Cycle.restrict (right_total F) c)]
  exact (P.exactness _ _).mpr (auditFullPrism_cohomologous31 F q c)

theorem auditFullPrism_chosenTransfer31 (hj : j.run.Bij) (x : Q.groups.X (-1)) :
    direct.run.run (-1) x = l.run.run (-1) ((j.run.inv hj).run (-1) x) := by
  obtain ⟨c,hc⟩ := B.onto ((j.run.inv hj).run (-1) x)
  have e := auditFullPrism_chosenClass31 F q l j direct c
  rw [hc,j.run.after_inv] at e
  exact e.symm

#print axioms auditFullPrism_chosenClass31
#print axioms auditFullPrism_chosenTransfer31
end HigherReconstruction.PointRecovery.Morita.Hoch.Model
