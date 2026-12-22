import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZero31

/-! Full cuts do not change morphisms.  An ambient isomorphism between
two included objects therefore has these very arrows in the cut. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]
variable (C : Category.{u,v,w} k) (P : C.Obj → Prop)
variable {X Y : Table.OriginalHZeroObj31 (cut C P).dg}

def originalHZeroCutLiftIso31
    (h : (originalHZeroCutInclusion31 C P).obj X ≅ (originalHZeroCutInclusion31 C P).obj Y) :
    X ≅ Y where
  hom := h.hom
  inv := h.inv
  hom_inv_id := h.hom_inv_id
  inv_hom_id := h.inv_hom_id

theorem originalHZeroCut_hom_ext31 {f g : X ⟶ Y}
    (h : (originalHZeroCutInclusion31 C P).map f = (originalHZeroCutInclusion31 C P).map g) :
    f = g :=
  h

#print axioms originalHZeroCutLiftIso31
#print axioms originalHZeroCut_hom_ext31
end HigherReconstruction.PointRecovery.Morita.Slice
end
