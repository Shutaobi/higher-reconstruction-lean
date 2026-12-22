import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualRelativeSectionUnitUniversal

/-! The identity scheme map has the literal identity canonical unit.
The genuine direct image along this map also identifies with the same
sheaf by identities on the same sections. This is the identity
comparison needed for transport along a scheme isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
universe u
variable {X : Scheme.{u}}

def nativeSameFActualRelativeIdentityUnit (M : X.Modules) :
    NativeActualRelativeSectionUnit (𝟙 X) M M where
  nat := 𝟙 M.val.presheaf
  smul_app _ _ _ := rfl

private def nativeSameFActualRelativeIdentityHom {M N : X.Modules}
    (eta : NativeActualRelativeSectionUnit (𝟙 X) M N) : M ⟶ N := by
  refine ⟨PresheafOfModules.homMk eta.nat ?_⟩
  intro W r x
  exact eta.smul_app W.unop r x

theorem nativeSameFActualRelativeIdentityUnit_isCanonical (M : X.Modules) :
    (nativeSameFActualRelativeIdentityUnit M).IsCanonicalPullbackUnit := by
  intro N
  constructor
  · intro f g h
    apply SheafOfModules.hom_ext
    ext W x
    exact congrArg (fun eta : NativeActualRelativeSectionUnit (𝟙 X) M N => eta.nat.app W x) h
  · intro eta
    refine ⟨nativeSameFActualRelativeIdentityHom eta, ?_⟩
    apply eq_of_nat
    ext W x
    rfl

def nativeSameFActualModuleDirectImageIdentityIso (M : X.Modules) :
    M ≅ nativeActualModuleDirectImage (𝟙 X) M where
  hom := (nativeSameFActualRelativeIdentityUnit M).toDirectImageHom
  inv := nativeSameFActualRelativeIdentityHom
    (fromDirectImageHom (g := 𝟙 X) (𝟙 (nativeActualModuleDirectImage (𝟙 X) M)))
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl

#print axioms nativeSameFActualRelativeIdentityUnit_isCanonical
#print axioms nativeSameFActualModuleDirectImageIdentityIso
end HigherReconstruction.D5ActualAffine
end
