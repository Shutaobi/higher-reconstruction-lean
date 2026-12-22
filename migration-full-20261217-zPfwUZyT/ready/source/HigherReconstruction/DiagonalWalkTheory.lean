import HigherReconstruction.DiagonalWalkTransfer
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


open Table.Walk
open Table.Graph

def gluing {C D : Category.{u,v,w} k} (F : QuasiEquivalence C D) : Category.{u,v,w} k :=
  ⟨C.Obj ⊕ D.Obj, glue F.toEmbedding⟩

/-- External theorem for the field-linear categories of one size:
the usual HH groups with their strict restriction along full
inclusions, and invertibility of the two restrictions for Keller's
graph of a quasi-equivalence. The middle category is not chosen
independently of the two endpoints. -/
structure Theory (k : Type u) [Field k] where
  atCat : ∀ C : Category.{u,v,w} k, Model.{u,v,w,r} C.dg
  restrict : ∀ {C D : Category.{u,v,w} k} (F : C.dg.Embedding D.dg) (q : Total F),
    FullMap F q (atCat C) (atCat D)
  qR : ∀ {C D : Category.{u,v,w} k} (F : QuasiEquivalence C D),
    (restrict (C:=D) (D:=gluing F) (right F.toEmbedding) (right_total _)).run.Bij
  qL : ∀ {C D : Category.{u,v,w} k} (F : QuasiEquivalence C D),
    (restrict (C:=C) (D:=gluing F) (left F.toEmbedding) (left_total _)).run.Bij

namespace Theory
variable (P : Theory.{u,v,w,r} k)
    {C D : Category.{u,v,w} k} (F : QuasiEquivalence C D)

def book : Book.{u,v,w,max v w r} k where
  atCategory C := (P.atCat C).reading
  graph {C D} F := Model.square
    (P.restrict (C:=C) (D:=gluing F) (left F.toEmbedding) (left_total _))
    (P.restrict (C:=D) (D:=gluing F) (right F.toEmbedding) (right_total _))
  qR := P.qR
  qL := P.qL

def trace (G : Route C D) : Trail G (P.atCat C).reading (P.atCat D).reading :=
  P.book.traceRoute G

theorem action (G : Route C D) (x : (P.atCat D).groups.X (-1)) :
    (P.atCat C).reading.act ((P.trace G).result.op.run (-1) x) =
      G.center ((P.atCat D).reading.act x) :=
  (P.trace G).result.center _

#print axioms book
#print axioms action
end Theory
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
