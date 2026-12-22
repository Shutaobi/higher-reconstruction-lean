import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! Exact roof comparison under two naturality squares. Cancellation is
along the very given left leg, not an existence assertion about roofs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u v u' v'
variable {C : Type u} {D : Type u'} [CategoryTheory.Category.{v} C] [CategoryTheory.Category.{v'} D]

theorem actualNativeShiftRoofClassJoin31 (S : C ⥤ D)
    {X Y Z : C} {X' Y' Z' : D}
    (x : S.obj X ≅ X') (y : S.obj Y ≅ Y') (z : S.obj Z ≅ Z')
    (v : X ⟶ Y) (d : Y ⟶ Z) (w : X ⟶ Z)
    (p : X' ≅ Y') (q : X' ⟶ Z') (d' : Y' ⟶ Z')
    (hv : S.map v ≫ y.hom = x.hom ≫ p.hom)
    (hw : S.map w ≫ z.hom = x.hom ≫ q)
    (hd : v ≫ d = w) (hd' : p.hom ≫ d' = q) :
    y.inv ≫ S.map d ≫ z.hom = d' := by
  have hp : p.hom ≫ y.inv = x.inv ≫ S.map v := by
    calc
      _ = x.inv ≫ (x.hom ≫ p.hom) ≫ y.inv := by
        simp only [← CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.id_comp]
      _ = x.inv ≫ (S.map v ≫ y.hom) ≫ y.inv := by rw [← hv]
      _ = _ := by
        simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
  apply (cancel_epi p.hom).mp
  calc
    _ = (p.hom ≫ y.inv) ≫ S.map d ≫ z.hom := (CategoryTheory.Category.assoc _ _ _).symm
    _ = x.inv ≫ (S.map v ≫ S.map d) ≫ z.hom := by
      simp only [hp, CategoryTheory.Category.assoc]
    _ = x.inv ≫ S.map w ≫ z.hom := by rw [← CategoryTheory.Functor.map_comp, hd]
    _ = q := by rw [hw, ← CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.id_comp]
    _ = _ := hd'.symm

#print axioms actualNativeShiftRoofClassJoin31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
