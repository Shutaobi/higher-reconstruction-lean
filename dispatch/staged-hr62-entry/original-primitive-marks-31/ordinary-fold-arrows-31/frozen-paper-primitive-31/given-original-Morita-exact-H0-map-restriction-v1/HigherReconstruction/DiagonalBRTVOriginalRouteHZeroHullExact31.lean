import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVHull

/-! Restrict the actual original H⁰ functor on the given dg route,
not an independently chosen equivalence. The Hull/full inclusions
leave morphisms literally unchanged; the only new object data are
the checked membership proofs. This does not assert functorial
equality with a different chosen zigzag through the supported dg
models. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]
set_option maxRecDepth 4700

def Category.hullOriginalHZeroInclusion31 (C : Morita.Category.{u,v,w} k) (K : C.Obj) :
    Table.OriginalHZeroObj31 (C.hull K).dg ⥤ Table.OriginalHZeroObj31 C.dg where
  obj X := ⟨X.val.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Route
variable {C D : Morita.Category.{u,v,w} k} (r : Route C D)
variable {K : C.Obj} {T : D.Obj} (hK : r.carries K T)

def originalHZeroFunctorOnHull31 :
    Table.OriginalHZeroObj31 (C.hull K).dg ⥤ Table.OriginalHZeroObj31 (D.hull T).dg where
  obj X := by
    let Y := (r.originalHZeroEquiv31.functor.obj ⟨X.val.val⟩).val
    have h : r.carries X.val.val Y :=
      (r.carries_iff_originalHZeroObjIso31 X.val.val Y).mpr ⟨Iso.refl _⟩
    exact ⟨⟨Y,r.into_hull hK h X.val.property⟩⟩
  map {X Y} f := r.originalHZeroEquiv31.functor.map
    (X:=⟨X.val.val⟩) (Y:=⟨Y.val.val⟩) f
  map_id X := r.originalHZeroEquiv31.functor.map_id ⟨X.val.val⟩
  map_comp f g := r.originalHZeroEquiv31.functor.map_comp f g

theorem originalHZeroFunctorOnHull_map31
    {X Y : Table.OriginalHZeroObj31 (C.hull K).dg} (f : X ⟶ Y) :
    (r.originalHZeroFunctorOnHull31 hK).map f =
      r.originalHZeroEquiv31.functor.map ((Category.hullOriginalHZeroInclusion31 C K).map f) := rfl

theorem originalHZeroFunctorOnHull_square31 :
    r.originalHZeroFunctorOnHull31 hK ⋙ Category.hullOriginalHZeroInclusion31 D T =
      Category.hullOriginalHZeroInclusion31 C K ⋙ r.originalHZeroEquiv31.functor := rfl

#print axioms Category.hullOriginalHZeroInclusion31
#print axioms originalHZeroFunctorOnHull31
#print axioms originalHZeroFunctorOnHull_map31
#print axioms originalHZeroFunctorOnHull_square31
end Route
end HigherReconstruction.PointRecovery.Morita
end
