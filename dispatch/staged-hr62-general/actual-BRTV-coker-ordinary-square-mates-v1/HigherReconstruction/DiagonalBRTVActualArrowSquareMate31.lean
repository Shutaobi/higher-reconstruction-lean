import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! The elementary mate of an exact square under literal isomorphisms.
No naturality assumption beyond the displayed arrows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
universe u v w z
variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]

theorem actualArrowSquare_reverseIsos31
    {X Y U V : C} {f : X ⟶ Y} {g : U ⟶ V}
    (i : X ≅ U) (j : Y ≅ V) (h : actualArrowSquare31 f i.hom j.hom g) :
    actualArrowSquare31 g i.inv j.inv f := by
  change f ≫ j.hom = i.hom ≫ g at h
  change g ≫ j.inv = i.inv ≫ f
  apply (cancel_mono j.hom).mp
  calc
    _ = g := by simp [Category.assoc]
    _ = i.inv ≫ (i.hom ≫ g) := by simp
    _ = _ := by rw [← h,Category.assoc]

theorem actualArrowSquare_mapFunctor31 (H : C ⥤ D)
    {X Y U V : C} {f : X ⟶ Y} {g : U ⟶ V}
    {i : X ⟶ U} {j : Y ⟶ V} (h : actualArrowSquare31 f i j g) :
    actualArrowSquare31 (H.map f) (H.map i) (H.map j) (H.map g) := by
  change f ≫ j = i ≫ g at h
  change H.map f ≫ H.map j = H.map i ≫ H.map g
  simpa only [H.map_comp] using congrArg (fun x => H.map x) h

#print axioms actualArrowSquare_reverseIsos31
#print axioms actualArrowSquare_mapFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
