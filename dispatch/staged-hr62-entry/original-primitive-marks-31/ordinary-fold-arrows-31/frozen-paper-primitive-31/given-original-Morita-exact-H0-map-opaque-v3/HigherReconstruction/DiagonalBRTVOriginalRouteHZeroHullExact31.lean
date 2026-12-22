import HigherReconstruction.DiagonalBRTVHZeroHullRestrictionFunctor31

/-! Restrict the exact original ordinary functor of the given route
on both genuine supporting hulls. Membership uses its own carries
relation; the morphism is the same one read before restriction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]
set_option maxRecDepth 4700

namespace Route
variable {C D : Morita.Category.{u,v,w} k} (r : Route C D)
variable {K : C.Obj} {T : D.Obj} (hK : r.carries K T)

include hK in
theorem originalHZeroPreservesHull31 (X : C.Obj) (hX : C.dg.Hull K X) :
    D.dg.Hull T (r.originalHZeroEquiv31.functor.obj ⟨X⟩).val := by
  let Y := (r.originalHZeroEquiv31.functor.obj ⟨X⟩).val
  have h : r.carries X Y :=
    (r.carries_iff_originalHZeroObjIso31 X Y).mpr ⟨Iso.refl _⟩
  exact r.into_hull hK h hX

def originalHZeroFunctorOnHull31 :
    Table.OriginalHZeroObj31 (C.hull K).dg ⥤ Table.OriginalHZeroObj31 (D.hull T).dg :=
  Category.restrictOriginalHZeroToHull31 r.originalHZeroEquiv31.functor
    (r.originalHZeroPreservesHull31 hK)

theorem originalHZeroFunctorOnHull_map31
    {X Y : Table.OriginalHZeroObj31 (C.hull K).dg} (f : X ⟶ Y) :
    (r.originalHZeroFunctorOnHull31 hK).map f =
      r.originalHZeroEquiv31.functor.map ((C.hullOriginalHZeroInclusion31 K).map f) := rfl

theorem originalHZeroFunctorOnHull_square31 :
    r.originalHZeroFunctorOnHull31 hK ⋙ D.hullOriginalHZeroInclusion31 T =
      C.hullOriginalHZeroInclusion31 K ⋙ r.originalHZeroEquiv31.functor :=
  Category.restrictOriginalHZeroToHull_square31 r.originalHZeroEquiv31.functor
    (r.originalHZeroPreservesHull31 hK)

#print axioms originalHZeroPreservesHull31
#print axioms originalHZeroFunctorOnHull31
#print axioms originalHZeroFunctorOnHull_map31
#print axioms originalHZeroFunctorOnHull_square31
end Route
end HigherReconstruction.PointRecovery.Morita
end
