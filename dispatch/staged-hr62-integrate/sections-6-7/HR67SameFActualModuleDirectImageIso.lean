import HigherReconstruction.HR67SameFActualModuleDirectImagePostcompose

/-! The existing actual direct-image map preserves identities,
composition, and hence the same module isomorphism. No change to the
underlying inverse opens or scalar restriction is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} (g : Y ⟶ X)
  {L M N : Y.Modules}

theorem nativeSameFActualModuleDirectImageMap_id :
    nativeSameFActualModuleDirectImageMap g (𝟙 M) =
      𝟙 (nativeActualModuleDirectImage g M) := by
  apply SheafOfModules.hom_ext
  ext W x
  rfl

theorem nativeSameFActualModuleDirectImageMap_comp (f : L ⟶ M) (h : M ⟶ N) :
    nativeSameFActualModuleDirectImageMap g f ≫ nativeSameFActualModuleDirectImageMap g h =
      nativeSameFActualModuleDirectImageMap g (f ≫ h) := by
  apply SheafOfModules.hom_ext
  ext W x
  rfl

def nativeSameFActualModuleDirectImageIso (e : M ≅ N) :
    nativeActualModuleDirectImage g M ≅ nativeActualModuleDirectImage g N where
  hom := nativeSameFActualModuleDirectImageMap g e.hom
  inv := nativeSameFActualModuleDirectImageMap g e.inv
  hom_inv_id := by
    rw [nativeSameFActualModuleDirectImageMap_comp, e.hom_inv_id, nativeSameFActualModuleDirectImageMap_id]
  inv_hom_id := by
    rw [nativeSameFActualModuleDirectImageMap_comp, e.inv_hom_id, nativeSameFActualModuleDirectImageMap_id]

#print axioms nativeSameFActualModuleDirectImageIso
end HigherReconstruction.D5ActualAffine
end
