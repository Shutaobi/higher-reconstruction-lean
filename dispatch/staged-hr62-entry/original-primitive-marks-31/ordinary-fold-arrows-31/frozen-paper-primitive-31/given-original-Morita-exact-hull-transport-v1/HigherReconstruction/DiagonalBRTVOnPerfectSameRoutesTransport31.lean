import HigherReconstruction.DiagonalBRTVPerfModel
import HigherReconstruction.DiagonalBRTVAdmitRoute

/-! Transfer a given genuine dg Morita comparison. Its original
perfect models and route are first used via OnPerfect.descend;
the two sides are then conjugated by the given actual dg routes.
No equivalence of ordinary H⁰ categories is promoted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k]
set_option maxRecDepth 4700

namespace PerfModel
variable (C : Category.{u,v,w} k)

def eligibleIdentity31 (h : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg) : PerfModel C where
  model := C
  yoneda := ⟨id,Table.identity C.dg⟩
  cones := h.1.2
  generates T := .base T

#print axioms eligibleIdentity31
end PerfModel

namespace OnPerfect
variable {C D C' D' : Category.{u,v,w} k}

def ofActualRoute31 (r : Route C D)
    (hC : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
    (hD : D.dg.Pretriangulated ∧ Table.Karoubi.closed D.dg) : OnPerfect C D :=
  ⟨PerfModel.eligibleIdentity31 C hC, PerfModel.eligibleIdentity31 D hD, r⟩

def transportAlongSameRoutes31 (p : OnPerfect C D)
    (l : Route C C') (r : Route D D')
    (hC : C'.dg.Pretriangulated ∧ Table.Karoubi.closed C'.dg)
    (hD : D'.dg.Pretriangulated ∧ Table.Karoubi.closed D'.dg) : OnPerfect C' D' :=
  ofActualRoute31
    (l.symm.trans ((p.descend ⟨l.pre.mpr hC.1,l.karoubi.mpr hC.2⟩
      ⟨r.pre.mpr hD.1,r.karoubi.mpr hD.2⟩).trans r)) hC hD

theorem transportAlongSameRoutes_equiv31 (p : OnPerfect C D)
    (l : Route C C') (r : Route D D')
    (hC : C'.dg.Pretriangulated ∧ Table.Karoubi.closed C'.dg)
    (hD : D'.dg.Pretriangulated ∧ Table.Karoubi.closed D'.dg) :
    (p.transportAlongSameRoutes31 l r hC hD).equiv =
      l.symm.trans ((p.descend ⟨l.pre.mpr hC.1,l.karoubi.mpr hC.2⟩
        ⟨r.pre.mpr hD.1,r.karoubi.mpr hD.2⟩).trans r) := rfl

#print axioms ofActualRoute31
#print axioms transportAlongSameRoutes31
#print axioms transportAlongSameRoutes_equiv31
end OnPerfect
end HigherReconstruction.PointRecovery.Morita
end
