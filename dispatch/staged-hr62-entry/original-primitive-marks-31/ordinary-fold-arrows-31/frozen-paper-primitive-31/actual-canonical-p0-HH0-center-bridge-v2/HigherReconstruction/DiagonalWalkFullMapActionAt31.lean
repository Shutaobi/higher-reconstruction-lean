import HigherReconstruction.DiagonalWalkLoopClosedAction31
import HigherReconstruction.DiagonalWalkFullMapActionOperands31

/-! Apply the actual full restriction's literal cocycle read to a
representative of the given HH⁰ class and evaluate at the same label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch.FullMap
open Table.Walk DiagonalClasses
universe u v w s a b
variable {k : Type u} [Field k] {U : Type w} {V : Type s}
variable {L : Table.{u,v,w} k U} {M : Table.{u,v,s} k V}
variable {F : L.Embedding M} {q : Total F}
variable {P : Model.{u,v,w,a} L} {Q : Model.{u,v,s,b} M}
variable (E : FullMap F q P Q)

theorem action_at31 (x : Q.groups.X (-1)) (i : U) :
    actionPullValue31 E x i = actionTargetValue31 (F:=F) (Q:=Q) x i := by
  obtain ⟨c,rfl⟩ := Q.onto x
  unfold actionPullValue31 actionTargetValue31
  rw [E.induces c]
  exact P.loops.action_of_literal_read31 Q.loops F
    (P.pull Q F q (⟨c⟩ : Q.reading.Rep)) i

#print axioms action_at31
end HigherReconstruction.PointRecovery.Morita.Hoch.FullMap
end
