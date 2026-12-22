import D5ActualMeetModuleSheafness
import D5ActualOriginalCechWindowAnchor

/-! The actual Čech coefficient of a finite face on the same original
scheme. It comes from the original T, including the empty augmentation
face. This is an ordinary sheaf of modules, not a derived functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechCoefficientSheaf (s : Finset (Fin 6)) :
    (literalSixChartScheme K).Modules :=
  nativeActualMeetCoefficientSheaf (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) T

theorem nativeD5OriginalCechCoefficientSheaf_sections (s : Finset (Fin 6))
    (V : (literalSixChartScheme K).Opens) :
    (nativeD5OriginalCechCoefficientSheaf K T s).val.presheaf.obj (op V) =
      T.val.presheaf.obj (op (nativeD5OriginalCechWindow K V s)) :=
  rfl

#print axioms nativeD5OriginalCechCoefficientSheaf
#print axioms nativeD5OriginalCechCoefficientSheaf_sections
end HigherReconstruction.D5ActualAffine
end
