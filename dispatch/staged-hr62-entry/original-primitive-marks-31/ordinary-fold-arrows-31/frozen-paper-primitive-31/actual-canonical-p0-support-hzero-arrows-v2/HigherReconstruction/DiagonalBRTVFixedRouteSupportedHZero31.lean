import HigherReconstruction.DiagonalBRTVSlice
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31

/-! The ordinary restriction of the H⁰ functor of this specific route
to its two full cuts. The arrow is inherited from that functor, not
chosen anew from an object-match relation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]

namespace Slice
variable (C : Category.{u,v,w} k) (P : C.Obj → Prop)

def originalHZeroCutInclusion31 :
    Table.OriginalHZeroObj31 (cut C P).dg ⥤ Table.OriginalHZeroObj31 C.dg where
  obj X := ⟨X.val.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

#print axioms originalHZeroCutInclusion31
end Slice

namespace Route
variable {C D : Category.{u,v,w} k} (r : Route C D)
variable (P : C.Obj → Prop) (Q : D.Obj → Prop)
variable (h : ∀ x y, r.carries x y → (P x ↔ Q y))

include h in
private theorem originalHZeroCut_target_mem31
    (X : Table.OriginalHZeroObj31 (Slice.cut C P).dg) :
    Q (r.originalHZeroEquiv31.functor.obj ⟨X.val.val⟩).val := by
  let Y := r.originalHZeroEquiv31.functor.obj ⟨X.val.val⟩
  have he : r.carries X.val.val Y.val :=
    (r.carries_iff_originalHZeroObjIso31 X.val.val Y.val).mpr ⟨Iso.refl Y⟩
  exact (h _ _ he).mp X.val.property

def originalHZeroCutFunctor31 :
    Table.OriginalHZeroObj31 (Slice.cut C P).dg ⥤
      Table.OriginalHZeroObj31 (Slice.cut D Q).dg where
  obj X := ⟨⟨(r.originalHZeroEquiv31.functor.obj ⟨X.val.val⟩).val,
    originalHZeroCut_target_mem31 r P Q h X⟩⟩
  map {X Y} f := r.originalHZeroEquiv31.functor.map
    (show (⟨X.val.val⟩ : Table.OriginalHZeroObj31 C.dg) ⟶ ⟨Y.val.val⟩ from f)
  map_id X := r.originalHZeroEquiv31.functor.map_id ⟨X.val.val⟩
  map_comp {X Y Z} f g := r.originalHZeroEquiv31.functor.map_comp
    (show (⟨X.val.val⟩ : Table.OriginalHZeroObj31 C.dg) ⟶ ⟨Y.val.val⟩ from f)
    (show (⟨Y.val.val⟩ : Table.OriginalHZeroObj31 C.dg) ⟶ ⟨Z.val.val⟩ from g)

theorem originalHZeroCutFunctor_fac31 :
    r.originalHZeroCutFunctor31 P Q h ⋙ Slice.originalHZeroCutInclusion31 D Q =
      Slice.originalHZeroCutInclusion31 C P ⋙ r.originalHZeroEquiv31.functor :=
  rfl

#print axioms originalHZeroCutFunctor31
#print axioms originalHZeroCutFunctor_fac31
end Route
end HigherReconstruction.PointRecovery.Morita
end
