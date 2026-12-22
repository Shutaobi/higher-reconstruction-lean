import HigherReconstruction.DiagonalBRTVSliceAllCarriage31
import HigherReconstruction.DiagonalBRTVPerfModel

/-! Restrict a given comparison at the perfect level using only the
actual marked pair at its own Yoneda labels. First use the verified
descend from these very perfect models, then restrict the actual
Hom path; no normalization on all coherent arrows is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.OnPerfect
universe u v w
variable {k : Type u} [Field k]
variable {C D : Morita.Category.{u,v,w} k} (p : OnPerfect C D)
variable (hC : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
  (hD : D.dg.Pretriangulated ∧ Table.Karoubi.closed D.dg)
variable {K : C.Obj} {T : D.Obj}
  (hK : p.equiv.carries (p.left.yoneda.obj K) (p.right.yoneda.obj T))
set_option maxRecDepth 4700

def markedHullRouteOfPerfect31 : Route (C.hull K) (D.hull T) :=
  ((p.descend hC hD).onHullCarryingAll31 (p.carries hC hD hK)).choose

theorem markedHullRouteOfPerfect_carries31
    (X : (C.hull K).Obj) (Y : (D.hull T).Obj)
    (hXY : p.equiv.carries (p.left.yoneda.obj X.val) (p.right.yoneda.obj Y.val)) :
    (p.markedHullRouteOfPerfect31 hC hD hK).carries X Y :=
  ((p.descend hC hD).onHullCarryingAll31 (p.carries hC hD hK)).choose_spec X Y
    (p.carries hC hD hXY)

#print axioms markedHullRouteOfPerfect31
#print axioms markedHullRouteOfPerfect_carries31
end HigherReconstruction.PointRecovery.Morita.OnPerfect
end
