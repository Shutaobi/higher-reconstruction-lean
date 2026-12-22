import HigherReconstruction.HR67SameFFiniteStructureCechSheafAugmentationMono
import HigherReconstruction.HR67SameFFiniteStructureCechBaseSheafAugmentation
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The first comparison map into the same chosen injective resolution,
and its exact equality on the original marked augmentation after f_*.
Injectivity of the supplied I⁰ is used solely for this extension. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable (X : Scheme.{u}) [CompactSpace X]
variable {I₀ : X.Modules} [Injective I₀]
  (i₀ : nativeStructureModule X ⟶ I₀)

def nativeSameFOriginalCechToChosenResolutionZero :
    nativeSameFFiniteStructureCechSheafCochains X 0 ⟶ I₀ := by
  letI : Mono (nativeSameFFiniteStructureCechSheafAugmentation X) :=
    nativeSameFFiniteStructureCechSheafAugmentation_mono X
  exact Injective.factorThru i₀ (nativeSameFFiniteStructureCechSheafAugmentation X)

theorem nativeSameFOriginalCechToChosenResolutionZero_comp :
    nativeSameFFiniteStructureCechSheafAugmentation X ≫
        nativeSameFOriginalCechToChosenResolutionZero X i₀ = i₀ := by
  letI : Mono (nativeSameFFiniteStructureCechSheafAugmentation X) :=
    nativeSameFFiniteStructureCechSheafAugmentation_mono X
  exact Injective.comp_factorThru i₀ (nativeSameFFiniteStructureCechSheafAugmentation X)

theorem nativeSameFOriginalCechToChosenResolutionZero_baseUnit {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    nativeSameFFiniteStructureCechBaseSheafAugmentation f ≫
        (nativeSameFActualModuleDirectImageFunctor f).map (nativeSameFOriginalCechToChosenResolutionZero X i₀) =
      (nativeActualRelativeStructureUnit f).toDirectImageHom ≫
        (nativeSameFActualModuleDirectImageFunctor f).map i₀ := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let u := (nativeActualRelativeStructureUnit f).toDirectImageHom
  let A := nativeSameFFiniteStructureCechSheafAugmentation X
  let l := nativeSameFOriginalCechToChosenResolutionZero X i₀
  change (u ≫ F.map A) ≫ F.map l = u ≫ F.map i₀
  rw [Category.assoc, ← F.map_comp, nativeSameFOriginalCechToChosenResolutionZero_comp X i₀]

#print axioms nativeSameFOriginalCechToChosenResolutionZero_comp
#print axioms nativeSameFOriginalCechToChosenResolutionZero_baseUnit
end HigherReconstruction.D5ActualAffine
end
