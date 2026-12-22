import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVHull

/-! Ordinary full-subcategory restriction with an opaque base
functor, hence no reduction of any particular dg-route equivalence
is needed to check the composition law. -/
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

namespace Category
variable {C D : Morita.Category.{u,v,w} k} {K : C.Obj} {T : D.Obj}
variable (F : Table.OriginalHZeroObj31 C.dg ⥤ Table.OriginalHZeroObj31 D.dg)
variable (hp : ∀ X : C.Obj, C.dg.Hull K X → D.dg.Hull T (F.obj ⟨X⟩).val)

def restrictOriginalHZeroToHull31 :
    Table.OriginalHZeroObj31 (C.hull K).dg ⥤ Table.OriginalHZeroObj31 (D.hull T).dg where
  obj X := ⟨⟨(F.obj ⟨X.val.val⟩).val,hp X.val.val X.val.property⟩⟩
  map {X Y} f := F.map (X:=⟨X.val.val⟩) (Y:=⟨Y.val.val⟩) f
  map_id X := F.map_id ⟨X.val.val⟩
  map_comp {X Y Z} f g := by
    let X₀ : Table.OriginalHZeroObj31 C.dg := ⟨X.val.val⟩
    let Y₀ : Table.OriginalHZeroObj31 C.dg := ⟨Y.val.val⟩
    let Z₀ : Table.OriginalHZeroObj31 C.dg := ⟨Z.val.val⟩
    let f₀ : X₀ ⟶ Y₀ := f
    let g₀ : Y₀ ⟶ Z₀ := g
    change F.map (f₀ ≫ g₀) = F.map f₀ ≫ F.map g₀
    exact F.map_comp f₀ g₀

theorem restrictOriginalHZeroToHull_square31 :
    restrictOriginalHZeroToHull31 F hp ⋙ D.hullOriginalHZeroInclusion31 T =
      C.hullOriginalHZeroInclusion31 K ⋙ F := rfl

#print axioms hullOriginalHZeroInclusion31
#print axioms restrictOriginalHZeroToHull31
#print axioms restrictOriginalHZeroToHull_square31
end Category
end HigherReconstruction.PointRecovery.Morita
end
