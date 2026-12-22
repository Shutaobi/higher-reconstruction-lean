import HigherReconstruction.DiagonalWalkModel
import HigherReconstruction.DiagonalGraphBook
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

theorem left_total (F : L.Embedding M) : Total (left F) :=
  fun _ _ _ => Function.bijective_id
theorem right_total (F : L.Embedding M) : Total (right F) :=
  fun _ _ _ => Function.bijective_id

/-- The bracket- and unit-preserving transfer for a full dg
subcategory, required to be induced by the literal pullback on our
signed degree-zero cocycles. -/
structure FullMap (F : L.Embedding M) (q : Total F)
    (P : Model.{u,v,w,r} L) (Q : Model.{u,v,s,t} M) where
  run : Transfer Q.groups P.groups
  induces : ∀ x, run.run (-1) (Q.cls x) = P.cls (Cycle.restrict q x)

universe d
namespace Model
variable {F : L.Embedding M}
    {P : Model.{u,v,w,r} L} {Q : Model.{u,v,s,t} M}
    {R : Model.{u,v,max w s,d} (glue F)}
    (l : FullMap (left F) (left_total F) P R) (j : FullMap (right F) (right_total F) Q R)

/-- In particular no cochain-level agreement at zero or unary
arity need be assumed for either restriction of this graph. -/
def square :
    Square.{u,v,w,max v w r,s,max v s t,max v w s d} F P.reading Q.reading where
  middle := R.reading
  l := l.run
  r := j.run
  left := P.pullRep R _ (left_total F)
  right := Q.pullRep R _ (right_total F)
  literalL x i := Subtype.ext (P.loops.head R.loops _ (P.pull R _ (left_total F) x) i)
  literalR x i := Subtype.ext (Q.loops.head R.loops _ (Q.pull R _ (right_total F) x) i)
  toL x := l.induces x.down
  toR x := j.induces x.down

#print axioms square
end Model
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
