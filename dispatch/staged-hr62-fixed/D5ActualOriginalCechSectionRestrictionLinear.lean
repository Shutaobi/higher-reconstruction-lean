import D5ActualOriginalCechCoefficientFace
import HigherReconstruction.D5GeoCechRestrictions

/-! Lower only one actual original Čech face to a linear map on the
sections over the same V. This is separate from the signed sum. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

abbrev NativeD5OriginalCechSectionCoefficient (s : Finset (Fin 6)) : Type u :=
  (chartSections V (nativeD5OriginalCechCoefficientSheaf K T s) : Type u)

def nativeD5OriginalCechSectionRestrictions (s : Finset (Fin 6)) (i : Face s) :
    NativeD5OriginalCechSectionCoefficient K T V (s.erase i.val) →ₗ[chartRing V]
      NativeD5OriginalCechSectionCoefficient K T V s :=
  ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s)).val.app (op V)).hom

theorem nativeD5OriginalCechSectionRestrictions_apply_actualWindow
    (s : Finset (Fin 6)) (i : Face s) (x : NativeD5OriginalCechSectionCoefficient K T V (s.erase i.val)) :
    (nativeD5OriginalCechSectionRestrictions K T V s i x :
      chartSections (nativeD5OriginalCechWindow K V s) T) =
        T.val.map (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset i.val s)).op x :=
  nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset i.val s) V x

#print axioms nativeD5OriginalCechSectionRestrictions
#print axioms nativeD5OriginalCechSectionRestrictions_apply_actualWindow
end HigherReconstruction.D5ActualAffine
end
