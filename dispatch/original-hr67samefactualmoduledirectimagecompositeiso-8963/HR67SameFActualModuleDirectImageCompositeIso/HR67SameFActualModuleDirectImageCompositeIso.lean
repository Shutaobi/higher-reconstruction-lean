import D5ActualRelativeSectionUnitIteratedDirectImage

/-! Grouping the two actual inverse opens identifies the direct image
along the composite with the iterated direct image. The comparison
uses the literal relative-unit dictionary, and is the identity on
the same underlying sections in both directions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
universe u
variable {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y) (P : Z.Modules)

def nativeSameFActualModuleDirectImageCompositeIso :
    nativeActualModuleDirectImage (h ≫ g) P ≅
      nativeActualModuleDirectImage g (nativeActualModuleDirectImage h P) where
  hom :=
    (throughDirectImage (g := g) (h := h)
      (fromDirectImageHom (g := h ≫ g) (M := P)
        (𝟙 (nativeActualModuleDirectImage (h ≫ g) P)))).toDirectImageHom
  inv :=
    ((throughDirectImage (g := g) (h := h) (P := P)).symm
      (fromDirectImageHom (g := g) (M := nativeActualModuleDirectImage h P)
        (𝟙 (nativeActualModuleDirectImage g (nativeActualModuleDirectImage h P))))).toDirectImageHom
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl

#print axioms nativeSameFActualModuleDirectImageCompositeIso
end HigherReconstruction.D5ActualAffine
end
