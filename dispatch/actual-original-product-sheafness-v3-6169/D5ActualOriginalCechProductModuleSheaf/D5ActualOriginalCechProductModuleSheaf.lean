import D5ActualOriginalCechProductModulePresheaf
import D5ActualOriginalCechProductSheafness

/-! The genuine original degree-n coefficient sheaf of modules:
the product module presheaf and its coordinatewise gluing are on
precisely the same literal original T section products. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechProductModuleSheaf (n : ℕ) : (literalSixChartScheme K).Modules :=
  ⟨nativeD5OriginalCechProductModulePresheaf K T n, nativeD5OriginalCechProductPresheaf_isSheaf K T n⟩

theorem nativeD5OriginalCechProductModuleSheaf_sections
    (n : ℕ) (V : (literalSixChartScheme K).Opens) :
    (nativeD5OriginalCechProductModuleSheaf K T n).val.presheaf.obj (op V) =
      AddCommGrpCat.of (NativeD5OriginalCechSectionSlots K T V n) :=
  rfl

#print axioms nativeD5OriginalCechProductModuleSheaf
#print axioms nativeD5OriginalCechProductModuleSheaf_sections
end HigherReconstruction.D5ActualAffine
end
