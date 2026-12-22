import D5ActualOriginalEndSingleZeroLowWindow
import D5ActualOriginalCechModuleChainEquations

/-! The canonical ordinary Čech augmentation on the degree
(-1,0,1) windows, with the exact same End sheaf. On every open the
degree-zero map is the already constructed original section map.
This is not a comparison with derived global sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndSingleZeroToCechLowWindow :
    nativeD5OriginalEndSingleZeroLowWindow K T ⟶ nativeD5OriginalEndCechUnaugmentedLowWindow K T where
  τ₁ := 0
  τ₂ := nativeD5OriginalCechModuleAugmentation K (nativeActualMeetEndModuleSheaf T)
  τ₃ := 0
  comm₁₂ := by
    simp only [nativeD5OriginalEndSingleZeroLowWindow, nativeD5OriginalEndCechUnaugmentedLowWindow,
      zero_comp]
  comm₂₃ := by
    change nativeD5OriginalCechModuleAugmentation K (nativeActualMeetEndModuleSheaf T) ≫
        nativeD5OriginalCechModuleDifferential K (nativeActualMeetEndModuleSheaf T) 0 =
      (0 : nativeActualMeetEndModuleSheaf T ⟶ nativeD5OriginalEndCechZeroModule K) ≫
        (0 : nativeD5OriginalEndCechZeroModule K ⟶
          nativeD5OriginalCechProductModuleSheaf K (nativeActualMeetEndModuleSheaf T) 1)
    rw [zero_comp]
    exact nativeD5OriginalCechModuleAugmentation_comp_differential_zero K (nativeActualMeetEndModuleSheaf T)

theorem nativeD5OriginalEndSingleZeroToCechLowWindow_middle :
    (nativeD5OriginalEndSingleZeroToCechLowWindow K T).τ₂ =
      nativeD5OriginalCechModuleAugmentation K (nativeActualMeetEndModuleSheaf T) := rfl

theorem nativeD5OriginalEndSingleZeroToCechLowWindow_sections
    (V : (literalSixChartScheme K).Opens)
    (x : chartSections V (nativeActualMeetEndModuleSheaf T)) :
    ((nativeD5OriginalEndSingleZeroToCechLowWindow K T).τ₂.val.app (op V) x :
      NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V 0) =
    nativeD5OriginalCechSectionAugmentation K (nativeActualMeetEndModuleSheaf T) V x :=
  nativeD5OriginalCechModuleAugmentation_sections K (nativeActualMeetEndModuleSheaf T) V x

#print axioms nativeD5OriginalEndSingleZeroToCechLowWindow
#print axioms nativeD5OriginalEndSingleZeroToCechLowWindow_middle
#print axioms nativeD5OriginalEndSingleZeroToCechLowWindow_sections
end HigherReconstruction.D5ActualAffine
end
