import D5ActualOriginalCechProductModuleSheaf
import D5ActualOriginalCechProductPresheafMaps

/-! The actual original augmentation and differential as sheaf
module morphisms. On every open their sections are exactly the
previous linear maps on the same original T coefficient products. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechModuleDifferential (n : ℕ) :
    nativeD5OriginalCechProductModuleSheaf K T n ⟶ nativeD5OriginalCechProductModuleSheaf K T (n + 1) := by
  refine ⟨PresheafOfModules.homMk (nativeD5OriginalCechProductPresheafDifferential K T n) ?_⟩
  intro V r x
  exact (nativeD5OriginalCechSectionDifferential K T V.unop n).map_smul r x

def nativeD5OriginalCechModuleAugmentation :
    T ⟶ nativeD5OriginalCechProductModuleSheaf K T 0 := by
  refine ⟨PresheafOfModules.homMk (nativeD5OriginalCechProductPresheafAugmentation K T) ?_⟩
  intro V r x
  exact (nativeD5OriginalCechSectionAugmentation K T V.unop).map_smul r x

theorem nativeD5OriginalCechModuleDifferential_sections (n : ℕ)
    (V : (literalSixChartScheme K).Opens) (x : NativeD5OriginalCechSectionSlots K T V n) :
    ((nativeD5OriginalCechModuleDifferential K T n).val.app (op V) x :
      NativeD5OriginalCechSectionSlots K T V (n + 1)) =
      nativeD5OriginalCechSectionDifferential K T V n x :=
  rfl

theorem nativeD5OriginalCechModuleAugmentation_sections (V : (literalSixChartScheme K).Opens)
    (x : chartSections V T) :
    ((nativeD5OriginalCechModuleAugmentation K T).val.app (op V) x :
      NativeD5OriginalCechSectionSlots K T V 0) =
      nativeD5OriginalCechSectionAugmentation K T V x :=
  rfl

#print axioms nativeD5OriginalCechModuleDifferential
#print axioms nativeD5OriginalCechModuleAugmentation
#print axioms nativeD5OriginalCechModuleDifferential_sections
#print axioms nativeD5OriginalCechModuleAugmentation_sections
end HigherReconstruction.D5ActualAffine
end
