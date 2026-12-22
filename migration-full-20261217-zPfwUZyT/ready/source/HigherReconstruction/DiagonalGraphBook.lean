import HigherReconstruction.DiagonalGraphTrail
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


/-- The local form of Keller §4.5–4.6 used on the path of enhancements:
a chosen representative model for every dg category and the two
graph restrictions at every single quasi-equivalence. No comparison
of composite arrows or of the centers of distinct categories. -/
structure Book (k : Type u) [Field k] where
  atCategory : ∀ C : Category.{u,v,w} k, Reading.{u,v,w,r} C.dg
  graph : ∀ {C D : Category.{u,v,w} k} (F : QuasiEquivalence C D),
    Square.{u,v,w,r,w,r,r} F.toEmbedding (atCategory C) (atCategory D)
  qR : ∀ {C D} (F : QuasiEquivalence C D), (graph F).r.Bij
  qL : ∀ {C D} (F : QuasiEquivalence C D), (graph F).l.Bij

namespace Book
variable (P : Book.{u,v,w,r} k)
  {C D : Category.{u,v,w} k} {A : Reading.{u,v,w,r} C.dg} {B : Reading.{u,v,w,r} D.dg}

/-- Fold the actual zigzag, taking the inverse only at a reversed edge. -/
def traceRoute (G : Route C D) : Trail G (P.atCategory C) (P.atCategory D) := by
  clear A B
  induction G with
  | forward F => exact .forward F (P.graph F) (P.qR F) (P.qL F)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

def compile (G : Route C D) (h : P.atCategory C = A) (h' : P.atCategory D = B) :
    Trail G A B := by
  subst A
  subst B
  exact P.traceRoute G

theorem coherent (G : Route C D) (h : P.atCategory C = A) (h' : P.atCategory D = B)
    (x : B.groups.X (-1)) :
    A.act ((P.compile G h h').result.op.run (-1) x) = G.center (B.act x) :=
  (P.compile G h h').result.center x

#print axioms traceRoute
#print axioms compile
#print axioms coherent
#check compile
end Book
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
