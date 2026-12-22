import HigherReconstruction.DiagonalWalkTransfer
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! The action of a literal full dg restriction on HH⁰, at the
same object labels. This follows from a single closed representative
and the real arity-zero restriction, not from a supposed independent
commuting map of centers. -/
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
    F.mapH i i ((P.reading.act (E.run.run (-1) x)).val i) =
      (Q.reading.act x).val (F.obj i) := by
  obtain ⟨c,rfl⟩ := Q.onto x
  rw [E.induces c]
  let h : Q.reading.Rep := ⟨c⟩
  let g := P.pullRep Q F q h
  have hz : onCycles (F.arrow.f i i) 0 ((P.reading.jet g).z i) =
      (Q.reading.jet h).z (F.obj i) :=
    Subtype.ext (P.loops.head Q.loops F (P.pull Q F q h) i)
  calc
    _ = F.mapH i i (Table.degreeZero ((P.reading.jet g).z i)) :=
      congrArg (F.mapH i i) (P.reading.value g i)
    _ = Table.degreeZero (onCycles (F.arrow.f i i) 0 ((P.reading.jet g).z i)) :=
      F.originalHZeroFunctor31_cycle ((P.reading.jet g).z i)
    _ = Table.degreeZero ((Q.reading.jet h).z (F.obj i)) :=
      congrArg Table.degreeZero hz
    _ = _ := (Q.reading.value h (F.obj i)).symm

#print axioms action_at31
end HigherReconstruction.PointRecovery.Morita.Hoch.FullMap
end
