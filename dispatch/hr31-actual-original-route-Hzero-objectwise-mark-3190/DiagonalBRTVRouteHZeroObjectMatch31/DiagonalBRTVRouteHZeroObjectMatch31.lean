import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! An object mark on a specific dg route is equivalent to an ordinary
isomorphism after the H⁰ functor of *that same route*. This statement
concerns objects only. It never confuses two arbitrary routes or
derives on-morphism naturality from endpoint matches. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
open DiagonalClasses (pick cls_pick)
universe u v w
variable {k : Type u} [Field k]

namespace Table
variable {O : Type w} (L : Table.{u,v,w} k O) {X Y : O}

def match_of_originalHZeroIso31 (e : (⟨X⟩ : OriginalHZeroObj31 L) ≅ ⟨Y⟩) :
    L.Match X Y :=
  ⟨pick (L.hom X Y) 0 e.hom, pick (L.hom Y X) 0 e.inv,
    by simpa only [degreeZero,cls_pick] using e.hom_inv_id,
    by simpa only [degreeZero,cls_pick] using e.inv_hom_id⟩

#print axioms match_of_originalHZeroIso31
end Table

namespace Route
variable {C D : Category.{u,v,w} k}

theorem carries_iff_originalHZeroObjIso31 (r : Route C D) :
    ∀ (X : C.Obj) (Y : D.Obj), r.carries X Y ↔
      Nonempty (r.originalHZeroEquiv31.functor.obj ⟨X⟩ ≅ ⟨Y⟩) := by
  induction r with
  | @forward C D F =>
    intro X Y
    change Nonempty (D.dg.Match (F.obj X) Y) ↔
      Nonempty ((⟨F.obj X⟩ : Table.OriginalHZeroObj31 D.dg) ≅ ⟨Y⟩)
    exact ⟨fun ⟨m⟩ => ⟨Table.originalHZeroMatchIso31 _ m⟩,
      fun ⟨i⟩ => ⟨Table.match_of_originalHZeroIso31 _ i⟩⟩
  | symm r ih =>
    intro X Y
    let E := r.originalHZeroEquiv31
    change r.carries Y X ↔ Nonempty (E.inverse.obj ⟨X⟩ ≅ ⟨Y⟩)
    constructor
    · intro h
      obtain ⟨e⟩ := (ih Y X).mp h
      exact ⟨(E.inverse.mapIso e.symm).trans (E.unitIso.symm.app ⟨Y⟩)⟩
    · rintro ⟨e⟩
      apply (ih Y X).mpr
      exact ⟨(E.functor.mapIso e.symm).trans (E.counitIso.app ⟨X⟩)⟩
  | trans r s ihr ihs =>
    intro X Z
    let E := r.originalHZeroEquiv31
    let F := s.originalHZeroEquiv31
    change (∃ Y, r.carries X Y ∧ s.carries Y Z) ↔
      Nonempty (F.functor.obj (E.functor.obj ⟨X⟩) ≅ ⟨Z⟩)
    constructor
    · rintro ⟨Y,hr,hs⟩
      obtain ⟨er⟩ := (ihr X Y).mp hr
      obtain ⟨es⟩ := (ihs Y Z).mp hs
      exact ⟨(F.functor.mapIso er).trans es⟩
    · rintro ⟨e⟩
      let Y := (E.functor.obj ⟨X⟩).val
      refine ⟨Y,(ihr X Y).mpr ⟨Iso.refl _⟩,(ihs Y Z).mpr ?_⟩
      exact ⟨e⟩

#print axioms carries_iff_originalHZeroObjIso31
end Route
end HigherReconstruction.PointRecovery.Morita
end
