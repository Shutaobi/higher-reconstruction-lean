import HigherReconstruction.DiagonalBRTVImageCone
import HigherReconstruction.DiagonalBRTVTransferClosed
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

/-- A chosen small enhancement of perfect modules. We record just
the dg Yoneda embedding, represented cones, and the defining finite
generation property of pretriangulated idempotent completion. In
particular there is no essential-surjectivity, equivalence to C or
preservation-of-ambient-cones field. The result below works even for
any presentation with these three properties. -/
structure PerfModel (C : Category.{u,v,w} k) where
  model : Category.{u,v,w} k
  yoneda : C.dg.Embedding model.dg
  cones : model.dg.Cones
  generates : ∀ T, model.dg.Span yoneda.obj T

namespace PerfModel
variable {C : Category.{u,v,w} k} (P : PerfModel C)

theorem detects {X Y : P.model.Obj} (a : P.model.dg.ZMap X Y 0)
    (h : ∀ x, Quasi (Table.post (P.yoneda.obj x) a)) :
    Nonempty (P.model.dg.Match X Y) :=
  Table.Span.detect P.cones P.generates a h

/-- The canonical Yoneda arrow in this very model, with essential
surjectivity proved by finite induction and shifted Hom detection. -/
def collapse (h : C.dg.Pretriangulated) (e : Table.Karoubi.closed C.dg) :
    QuasiEquivalence C P.model :=
  ⟨P.yoneda,P.yoneda.dense h.2 P.cones P.generates h.1 e⟩

#print axioms detects
#print axioms collapse
end PerfModel

/-- An *unmarked* dg equivalence of selected perfect enhancements
(manuscript lines 323–327), not an equivalence of the underlying
H⁰ categories and not an assumed dg route between C and D. -/
structure OnPerfect (C D : Category.{u,v,w} k) where
  left : PerfModel C
  right : PerfModel D
  equiv : Route left.model right.model

namespace OnPerfect
variable {C D : Category.{u,v,w} k} (p : OnPerfect C D)

def descend (hc : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
    (hd : D.dg.Pretriangulated ∧ Table.Karoubi.closed D.dg) : Route C D :=
  ((Route.forward (p.left.collapse hc.1 hc.2)).trans p.equiv).trans
    (Route.forward (p.right.collapse hd.1 hd.2)).symm

theorem carries (hc : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
    (hd : D.dg.Pretriangulated ∧ Table.Karoubi.closed D.dg) {x : C.Obj} {y : D.Obj}
    (h : p.equiv.carries (p.left.yoneda.obj x) (p.right.yoneda.obj y)) :
    (p.descend hc hd).carries x y :=
  ⟨_,⟨_,⟨Table.Match.refl _ _⟩,h⟩,⟨Table.Match.refl _ _⟩⟩

#print axioms descend
#print axioms carries
end OnPerfect
end HigherReconstruction.PointRecovery.Morita
end
