import D5ActualModuleDirectImage
import D5ActualRelativeSectionUnitPostcompose

/-! Transport a given original bundle along a specified exact
scheme isomorphism by direct image along its inverse. This
construction deliberately takes the given original bundle and
original marking, without choosing a bundle on its target. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualModuleDirectImageMap (g : Y ⟶ X) {M N : Y.Modules} (f : M ⟶ N) :
    nativeActualModuleDirectImage g M ⟶ nativeActualModuleDirectImage g N := by
  refine ⟨PresheafOfModules.homMk (nativeActualSectionsOnPreimagesMap g f) ?_⟩
  intro W r x
  let V := g ⁻¹ᵁ W.unop
  let F : chartSections V M →ₗ[Y.presheaf.obj (op V)] chartSections V N := (f.val.app (op V)).hom
  let a : chartRing V := (g.app W.unop).hom r
  let z : chartSections V M := x
  change F (a • z) = a • F z
  exact map_smul F a z

def nativeActualModuleDirectImageFunctor (g : Y ⟶ X) : Y.Modules ⥤ X.Modules where
  obj := nativeActualModuleDirectImage g
  map := nativeActualModuleDirectImageMap g
  map_id M := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  map_comp f k := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl

def nativeActualBundleTransportAlongIso (e : X ≅ Y) : Y.Modules ⥤ X.Modules :=
  nativeActualModuleDirectImageFunctor e.inv

theorem nativeActualBundleTransportAlongIso_preserves_mark (e : X ≅ Y)
    {A T : Y.Modules} (j : A ⟶ T) (p : T ⟶ A) (e₀ : T ⟶ T) (mark : p ≫ j = e₀) :
    (nativeActualBundleTransportAlongIso e).map p ≫ (nativeActualBundleTransportAlongIso e).map j =
      (nativeActualBundleTransportAlongIso e).map e₀ := by
  rw [← Functor.map_comp, mark]

#print axioms nativeActualModuleDirectImageMap
#print axioms nativeActualModuleDirectImageFunctor
#print axioms nativeActualBundleTransportAlongIso_preserves_mark
end HigherReconstruction.D5ActualAffine
end
