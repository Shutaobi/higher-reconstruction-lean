import HigherReconstruction.DiagonalWalkActualHRestriction31
import HigherReconstruction.DiagonalWalkTransfer

/-! The literal Keller arrow on the same two restrictions of the
same graph. Its readback is an actual class of a common cochain, not
a separately chosen equivalence with an unrelated model. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk Table.Graph DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) (r : ℤ)
set_option maxHeartbeats 1330000
set_option synthInstance.maxHeartbeats 150000

def actualWalkGraphMap31 (q : Function.Bijective (actualWalkPullH31 (right_total F) r)) :
    H (actualWalkHochschild31 M) r →ₗ[k] H (actualWalkHochschild31 L) r :=
  (actualWalkPullH31 (left_total F) r).comp
    (LinearEquiv.ofBijective (actualWalkPullH31 (right_total F) r) q).symm.toLinearMap

theorem actualWalkGraphMap31_pull (q : Function.Bijective (actualWalkPullH31 (right_total F) r))
    (x : H (actualWalkHochschild31 (glue F)) r) :
    actualWalkGraphMap31 F r q (actualWalkPullH31 (right_total F) r x)=
      actualWalkPullH31 (left_total F) r x := by
  let E := LinearEquiv.ofBijective (actualWalkPullH31 (right_total F) r) q
  change actualWalkPullH31 (left_total F) r (E.symm (E x))=
    actualWalkPullH31 (left_total F) r x
  exact congrArg (actualWalkPullH31 (left_total F) r) (E.symm_apply_apply x)

theorem actualWalkGraphMap31_class (q : Function.Bijective (actualWalkPullH31 (right_total F) r))
    (e : Cycle (glue F) r) :
    actualWalkGraphMap31 F r q (actualWalkClass31 (Cycle.restrict (right_total F) e))=
      actualWalkClass31 (Cycle.restrict (left_total F) e) :=
  (congrArg (actualWalkGraphMap31 F r q) (actualWalkPullH31_literal (right_total F) e).symm).trans
    ((actualWalkGraphMap31_pull F r q (actualWalkClass31 e)).trans
      (actualWalkPullH31_literal (left_total F) e))

theorem actualWalkGraphMap31_commonRepresentative
    (q : Function.Bijective (actualWalkPullH31 (right_total F) r)) (c : Cycle M r) :
    ∃ e : Cycle (glue F) r,
      actualWalkClass31 (Cycle.restrict (right_total F) e)=actualWalkClass31 c ∧
      actualWalkGraphMap31 F r q (actualWalkClass31 c)=actualWalkClass31 (Cycle.restrict (left_total F) e) := by
  obtain ⟨g,hg⟩ := q.surjective (actualWalkClass31 c)
  obtain ⟨e,he⟩ := actualWalkClass31_surjective g
  have h : actualWalkClass31 (Cycle.restrict (right_total F) e)=actualWalkClass31 c :=
    (actualWalkPullH31_literal (right_total F) e).symm.trans
      ((congrArg (actualWalkPullH31 (right_total F) r) he).trans hg)
  exact ⟨e,h,(congrArg (actualWalkGraphMap31 F r q) h.symm).trans (actualWalkGraphMap31_class F r q e)⟩

#print axioms actualWalkGraphMap31_pull
#print axioms actualWalkGraphMap31_class
#print axioms actualWalkGraphMap31_commonRepresentative
end HigherReconstruction.PointRecovery.Morita.Hoch
end
