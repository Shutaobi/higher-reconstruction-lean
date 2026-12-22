import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Realize a named Route.carries mark as an isomorphism for that very
route's H⁰ equivalence. This uses the units of the actual backwards
legs, not an independently supplied matching equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem originalHZeroEquiv31_carries (r : Route C D) :
    ∀ {X : C.Obj} {Y : D.Obj}, r.carries X Y →
      Nonempty ((r.originalHZeroEquiv31).functor.obj (⟨X⟩ : Table.OriginalHZeroObj31 C.dg) ≅
        (⟨Y⟩ : Table.OriginalHZeroObj31 D.dg)) := by
  induction r with
  | forward G =>
    intro X Y h
    obtain ⟨m⟩ := h
    exact ⟨Table.originalHZeroMatchIso31 _ m⟩
  | symm a ih =>
    intro X Y h
    obtain ⟨m⟩ := ih h
    let E := a.originalHZeroEquiv31
    exact ⟨(E.inverse.mapIso m.symm).trans (E.unitIso.app ⟨Y⟩).symm⟩
  | trans a b ih jh =>
    intro X Y h
    obtain ⟨_,ha,hb⟩ := h
    obtain ⟨i⟩ := ih ha
    obtain ⟨j⟩ := jh hb
    exact ⟨((b.originalHZeroEquiv31).functor.mapIso i).trans j⟩

#print axioms originalHZeroEquiv31_carries
end HigherReconstruction.PointRecovery.Morita.Route
end
