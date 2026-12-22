import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVReplete

/-! Opposite traversal of the very same right route cancels at the
level of object matches. The inverse and unit are those of that
route's original H⁰ equivalence, and output a closed Match. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {C D E : Category.{u,v,w} k}

theorem carries_commonTarget_match21 (r : Route C D) {X Y : C.Obj} {Z : D.Obj}
    (hx : r.carries X Z) (hy : r.carries Y Z) : Nonempty (C.dg.Match X Y) := by
  let e := r.originalHZeroEquiv31
  obtain ⟨a⟩ := (r.carries_iff_originalHZeroObjIso31 X Z).mp hx
  obtain ⟨b⟩ := (r.carries_iff_originalHZeroObjIso31 Y Z).mp hy
  let i := (e.unitIso.app ⟨X⟩).trans
    ((e.inverse.mapIso (a.trans b.symm)).trans (e.unitIso.symm.app ⟨Y⟩))
  exact ⟨Table.match_of_originalHZeroIso31 C.dg i⟩

theorem carries_of_sameRight_cancel21 (q : Route C D) (r : Route D E)
    {X : C.Obj} {Y : D.Obj} (h : ((q.trans r).trans r.symm).carries X Y) :
    q.carries X Y := by
  obtain ⟨Z,⟨Y₀,hq,hr⟩,hY⟩ := h
  obtain ⟨m⟩ := r.carries_commonTarget_match21 hr hY
  exact q.replete (Table.Match.refl _ X) m hq

#print axioms carries_commonTarget_match21
#print axioms carries_of_sameRight_cancel21
end HigherReconstruction.PointRecovery.Morita.Route
end
