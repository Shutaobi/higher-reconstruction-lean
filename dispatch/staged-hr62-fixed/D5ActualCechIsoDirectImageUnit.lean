import D5ActualBundleTransportAlongIso
import D5ActualBaseChangeAlongRingIso
import D5ActualSchemeIsoAppRingEquiv

/-! In the direction from the transported bundle back to the given
published bundle, the relative section unit is the literal identity
of sections over the inverse open. The actual ring map is the fixed
scheme isomorphism's section map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualModuleDirectImageSectionUnit (g : Y ⟶ X) (T : Y.Modules) :
    NativeActualRelativeSectionUnit g (nativeActualModuleDirectImage g T) T where
  nat := 𝟙 _
  smul_app _ _ _ := rfl

theorem nativeActualModuleDirectImageSectionUnit_isoBaseChange
    (ε : X ≅ Y) (T : Y.Modules) (W : X.Opens) :
    (nativeActualModuleDirectImageSectionUnit ε.inv T).IsActualAffineBaseChange W := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing ε.inv W
  letI : Algebra R D := (ε.inv.app W).hom.toAlgebra
  letI : Module R (chartSections (ε.inv ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (ε.inv ⁻¹ᵁ W) T) (ε.inv.app W).hom
  letI : IsScalarTower R D (chartSections (ε.inv ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  change IsBaseChange D ((nativeActualModuleDirectImageSectionUnit ε.inv T).sectionAt W)
  apply actualBaseChange_of_bijective_ring_map_and_sections
  · exact (nativeActualIsoAppRingEquiv ε W).bijective
  · exact ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩

#print axioms nativeActualModuleDirectImageSectionUnit
#print axioms nativeActualModuleDirectImageSectionUnit_isoBaseChange
end HigherReconstruction.D5ActualAffine
end
