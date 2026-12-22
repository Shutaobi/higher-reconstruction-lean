import D5ActualOriginalEndSingleZeroToCechLowWindow

/-! Applying the actual sheaf-module evaluation to the two low windows
and their augmentation. The coefficient ring is the literal section
ring on V. Preservation of zero maps, not exactness of Γ, is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndLowSectionEvaluation (V : (literalSixChartScheme K).Opens) :
    (literalSixChartScheme K).Modules ⥤
      ModuleCat.{u} ((literalSixChartScheme K).ringCatSheaf.val.obj (op V)) :=
  SheafOfModules.evaluation (literalSixChartScheme K).ringCatSheaf (op V)

local instance nativeD5OriginalEndLowSectionEvaluation_preservesZero
    (V : (literalSixChartScheme K).Opens) :
    (nativeD5OriginalEndLowSectionEvaluation K V).PreservesZeroMorphisms where
  map_zero := by intros; rfl

theorem nativeD5OriginalEndLowSectionEvaluation_zero
    (V : (literalSixChartScheme K).Opens) :
    IsZero ((nativeD5OriginalEndLowSectionEvaluation K V).obj (nativeD5OriginalEndCechZeroModule K)) :=
  (nativeD5OriginalEndLowSectionEvaluation K V).map_isZero (nativeD5OriginalEndCechZeroModule_isZero K)

def nativeD5OriginalEndSingleZeroToCechLowSections (V : (literalSixChartScheme K).Opens) :
    (nativeD5OriginalEndSingleZeroLowWindow K T).map (nativeD5OriginalEndLowSectionEvaluation K V) ⟶
      (nativeD5OriginalEndCechUnaugmentedLowWindow K T).map (nativeD5OriginalEndLowSectionEvaluation K V) :=
  (nativeD5OriginalEndLowSectionEvaluation K V).mapShortComplex.map
    (nativeD5OriginalEndSingleZeroToCechLowWindow K T)

theorem nativeD5OriginalEndSingleZeroToCechLowSections_middle
    (V : (literalSixChartScheme K).Opens)
    (x : chartSections V (nativeActualMeetEndModuleSheaf T)) :
    ((nativeD5OriginalEndSingleZeroToCechLowSections K T V).τ₂ x :
      NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V 0) =
    nativeD5OriginalCechSectionAugmentation K (nativeActualMeetEndModuleSheaf T) V x :=
  nativeD5OriginalEndSingleZeroToCechLowWindow_sections K T V x

theorem nativeD5OriginalEndCechLowSections_differential
    (V : (literalSixChartScheme K).Opens)
    (x : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V 0) :
    (((nativeD5OriginalEndCechUnaugmentedLowWindow K T).map
        (nativeD5OriginalEndLowSectionEvaluation K V)).g x :
      NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V 1) =
    nativeD5OriginalCechSectionDifferential K (nativeActualMeetEndModuleSheaf T) V 0 x :=
  nativeD5OriginalCechModuleDifferential_sections K (nativeActualMeetEndModuleSheaf T) 0 V x

#print axioms nativeD5OriginalEndLowSectionEvaluation_zero
#print axioms nativeD5OriginalEndSingleZeroToCechLowSections
#print axioms nativeD5OriginalEndSingleZeroToCechLowSections_middle
#print axioms nativeD5OriginalEndCechLowSections_differential
end HigherReconstruction.D5ActualAffine
end
