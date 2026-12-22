import HigherReconstruction.HR67SameFActualModuleDirectImagePostcompose

/-! Bundle the existing actual pushforward of module sheaves on the
same scheme morphism. Its object, morphism, and all-open reads are
the native direct images already used in the original Čech argument.
This gives the additive ordinary functor, not its right-derived functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

def nativeSameFActualModuleDirectImageFunctor : Y.Modules ⥤ X.Modules where
  obj := nativeActualModuleDirectImage f
  map := nativeSameFActualModuleDirectImageMap f
  map_id M := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp u v := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

instance nativeSameFActualModuleDirectImageFunctor_additive :
    (nativeSameFActualModuleDirectImageFunctor f).Additive where
  map_add := by
    intro M N u v
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

theorem nativeSameFActualModuleDirectImageFunctor_map_app
    {M N : Y.Modules} (v : M ⟶ N) (W : X.Opens) (x : chartSections (f ⁻¹ᵁ W) M) :
    (((nativeSameFActualModuleDirectImageFunctor f).map v).val.app (op W)).hom x =
      (v.val.app (op (f ⁻¹ᵁ W))).hom x :=
  rfl

#print axioms nativeSameFActualModuleDirectImageFunctor
#print axioms nativeSameFActualModuleDirectImageFunctor_additive
#print axioms nativeSameFActualModuleDirectImageFunctor_map_app
end HigherReconstruction.D5ActualAffine
end
