import D5ActualOriginalSameUExtQuotientArrow
import D5ActualOriginalSameUExtKernelAnchoredSecondLift

/-! The actual quotient of the same old twisted extension is
surjective on sections of every open contained in one original
anchor. This is a local lift, not a global or natural splitting. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExtQuotient_anchored_sectionSurjective
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)
    (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) :
    Function.Surjective (fun w : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c) =>
      (nativeD5OriginalSameUExtQuotient K T c).val.app (op V) w) := by
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let C := nativeD5OriginalCechProductModuleSheaf K T 0
  intro z
  obtain ⟨w, hw⟩ := nativeD5OriginalSameUExtKernel_anchored_secondLift K T V c closed a h z
  refine ⟨w, nativeD5OriginalCechSectionAugmentation_injective K T V ?_⟩
  exact (congrArg (fun f : E ⟶ C => f.val.app (op V) w)
    (nativeD5OriginalSameUExtQuotient_aug K T c)).trans hw

#print axioms nativeD5OriginalSameUExtQuotient_anchored_sectionSurjective
end HigherReconstruction.D5ActualAffine
end
