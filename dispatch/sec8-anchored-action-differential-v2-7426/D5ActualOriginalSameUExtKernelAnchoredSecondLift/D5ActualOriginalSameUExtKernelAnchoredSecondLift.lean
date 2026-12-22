import D5ActualOriginalSameUExtKernelSectionPair
import D5ActualOriginalSameUExtAnchorLocalSolution

/-! On one of the original anchored opens, the actual kernel's
second projection lifts the original augmented section. No
quotient arrow, epi, exactness, or splitting is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalSameUExtKernel_anchored_secondLift
    (V : (literalSixChartScheme K).Opens)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (z : chartSections V T) :
    ∃ w : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c),
      (nativeD5OriginalSameUExtTwistedKernel_snd K T c).val.app (op V) w =
        nativeD5OriginalCechSectionAugmentation K T V z := by
  let y := nativeD5OriginalCechSectionAugmentation K T V z
  obtain ⟨x, hx, hy⟩ := nativeD5OriginalSameUExtTwistedBlock_anchoredSolutions K T V c closed a h z
  obtain ⟨w, _, hw⟩ := nativeD5OriginalSameUExtKernel_sectionOfPair K T c V x y hx hy
  exact ⟨w, hw⟩

#print axioms nativeD5OriginalSameUExtKernel_anchored_secondLift
end HigherReconstruction.D5ActualAffine
end
