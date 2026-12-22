import D5ActualOriginalSameUExtInclusionArrow
import D5ActualOriginalCechAugmentationSectionInjective

/-! The actual inclusion of the original twisted-kernel
extension is injective on each literal open. Its first coordinate
is the ordinary augmented section, so this proof uses the actual
first projection and no global splitting or perverse input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExtInclusion_sectionInjective
    (V : (literalSixChartScheme K).Opens) :
    Function.Injective (fun x : chartSections V T =>
      (nativeD5OriginalSameUExtInclusion K T c).val.app (op V) x) := by
  let C := nativeD5OriginalCechProductModuleSheaf K T 0
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let i : T ⟶ E := nativeD5OriginalSameUExtInclusion K T c
  let p : E ⟶ C := nativeD5OriginalSameUExtTwistedKernel_fst K T c
  have e : i ≫ p = nativeD5OriginalCechModuleAugmentation K T :=
    nativeD5OriginalSameUExtInclusion_fst K T c
  have read (z : chartSections V T) :
      p.val.app (op V) (i.val.app (op V) z) =
        nativeD5OriginalCechSectionAugmentation K T V z :=
    (congrArg (fun f : T ⟶ C => f.val.app (op V) z) e).trans
      (nativeD5OriginalCechModuleAugmentation_sections K T V z)
  intro x y h
  apply nativeD5OriginalCechSectionAugmentation_injective K T V
  exact (read x).symm.trans
    ((congrArg (fun z : chartSections V E => p.val.app (op V) z) h).trans (read y))

#print axioms nativeD5OriginalSameUExtInclusion_sectionInjective
end HigherReconstruction.D5ActualAffine
end
