import D5ActualOriginalCechProductModuleMaps
import D5ActualOriginalCechSectionDifferentialSquare
import D5ActualOriginalCechSectionAugmentationZero

/-! Chain equations for the actual original sheaf-module arrows,
using the same equations on every original open. Nothing here
takes global sections as an exact functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechModuleDifferential_square (n : ℕ) :
    nativeD5OriginalCechModuleDifferential K T n ≫ nativeD5OriginalCechModuleDifferential K T (n + 1) =
      0 := by
  apply SheafOfModules.hom_ext
  ext V : 2
  apply LinearMap.ext
  intro x
  let c : NativeD5OriginalCechSectionSlots K T V.unop n := x
  have read : nativeD5OriginalCechSectionDifferential K T V.unop (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V.unop n c) = 0 :=
    DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_square K T V.unop n) c
  exact read

theorem nativeD5OriginalCechModuleAugmentation_comp_differential_zero :
    nativeD5OriginalCechModuleAugmentation K T ≫ nativeD5OriginalCechModuleDifferential K T 0 = 0 := by
  apply SheafOfModules.hom_ext
  ext V : 2
  apply LinearMap.ext
  intro x
  let c : chartSections V.unop T := x
  have read : nativeD5OriginalCechSectionDifferential K T V.unop 0
      (nativeD5OriginalCechSectionAugmentation K T V.unop c) = 0 :=
    DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K T V.unop) c
  exact read

#print axioms nativeD5OriginalCechModuleDifferential_square
#print axioms nativeD5OriginalCechModuleAugmentation_comp_differential_zero
end HigherReconstruction.D5ActualAffine
end
