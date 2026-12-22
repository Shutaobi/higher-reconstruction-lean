import D5ActualRelativeSectionUnitDirectImageHom

/-! The ordinary direct image of a sheaf module morphism on the
same given scheme map, followed by a unit. This aligns the actual
unit-Hom dictionary with composition in the ordinary pullback
adjunction; it does not construct the pullback or its unit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X C : Scheme.{u}}

def nativeSameFActualModuleDirectImageMap
    (i : C ⟶ X) {M N : C.Modules} (u : M ⟶ N) :
    nativeActualModuleDirectImage i M ⟶ nativeActualModuleDirectImage i N := by
  refine ⟨PresheafOfModules.homMk (nativeActualSectionsOnPreimagesMap i u) ?_⟩
  intro W r x
  let V := i ⁻¹ᵁ W.unop
  let b : chartRing V := (i.app W.unop).hom r
  let h : chartSections V M →ₗ[chartRing V] chartSections V N :=
    (u.val.app (op V)).hom
  let y : chartSections V M := x
  change h (b • y) = b • h y
  exact h.map_smul b y

theorem nativeSameFActualModuleDirectImageMap_app
    (i : C ⟶ X) {M N : C.Modules} (u : M ⟶ N)
    (W : X.Opens) (x : chartSections (i ⁻¹ᵁ W) M) :
    ((nativeSameFActualModuleDirectImageMap i u).val.app (op W)).hom x =
      (u.val.app (op (i ⁻¹ᵁ W))).hom x := rfl

namespace NativeActualRelativeSectionUnit
variable {i : C ⟶ X} {L : X.Modules} {M N : C.Modules}

theorem nativeSameFActualToDirectImageHom_postcompose
    (η : NativeActualRelativeSectionUnit i L M) (u : M ⟶ N) :
    (η.postcompose u).toDirectImageHom =
      η.toDirectImageHom ≫ nativeSameFActualModuleDirectImageMap i u := by
  apply SheafOfModules.hom_ext
  ext W x
  rfl

#print axioms nativeSameFActualToDirectImageHom_postcompose
end NativeActualRelativeSectionUnit

#print axioms nativeSameFActualModuleDirectImageMap
#print axioms nativeSameFActualModuleDirectImageMap_app
end HigherReconstruction.D5ActualAffine
end
