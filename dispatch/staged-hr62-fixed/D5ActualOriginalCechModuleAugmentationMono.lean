import D5ActualOriginalCechAugmentationSectionInjective
import D5ActualOriginalCechProductModuleMaps

/-! The actual augmentation of original T into the literal
coefficient-product sheaf is monic in the scheme module category. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechModuleAugmentation_mono :
    Mono (nativeD5OriginalCechModuleAugmentation K T) := by
  constructor
  intro M f g eq
  apply SheafOfModules.hom_ext
  ext V x
  apply nativeD5OriginalCechSectionAugmentation_injective K T V.unop
  exact congrArg (fun j : M ⟶ nativeD5OriginalCechProductModuleSheaf K T 0 => j.val.app V x) eq

#print axioms nativeD5OriginalCechModuleAugmentation_mono
end HigherReconstruction.D5ActualAffine
end
