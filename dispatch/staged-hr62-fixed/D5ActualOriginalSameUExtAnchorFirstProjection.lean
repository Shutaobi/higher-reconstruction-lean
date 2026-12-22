import D5ActualOriginalSameUExtInclusionArrow
import D5ActualOriginalCechProductProjection
import D5ActualOriginalCechAnchorHZero

/-! Project the actual twisted kernel to the first coordinate at
one literal singleton. The existing inclusion reads as that
singleton's actual augmentation, before any use of a closed c. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

def nativeD5OriginalSameUExtAnchorFirstProjection (a : Fin 6) :
    nativeD5OriginalSameUExtTwistedKernel K T c ⟶
      nativeD5OriginalCechCoefficientSheaf K T (nativeD5OriginalCechAnchorSingletonIndex a).val :=
  nativeD5OriginalSameUExtTwistedKernel_fst K T c ≫
    nativeD5OriginalCechProductProjection K T 0 (nativeD5OriginalCechAnchorSingletonIndex a)

theorem nativeD5OriginalSameUExtAnchorFirstProjection_inclusion_sections
    (a : Fin 6) (V : (literalSixChartScheme K).Opens) (x : chartSections V T) :
    (nativeD5OriginalSameUExtAnchorFirstProjection K T c a).val.app (op V)
        ((nativeD5OriginalSameUExtInclusion K T c).val.app (op V) x) =
      (nativeD5OriginalCechAugmentationLeg K T (nativeD5OriginalCechAnchorSingletonIndex a).val).val.app
        (op V) x := by
  let s := nativeD5OriginalCechAnchorSingletonIndex a
  let C := nativeD5OriginalCechProductModuleSheaf K T 0
  let i := nativeD5OriginalSameUExtInclusion K T c
  let f := nativeD5OriginalSameUExtTwistedKernel_fst K T c
  let r := nativeD5OriginalCechProductProjection K T 0 s
  let z : NativeD5OriginalCechSectionSlots K T V 0 := nativeD5OriginalCechSectionAugmentation K T V x
  have h : f.val.app (op V) (i.val.app (op V) x) = z :=
    (congrArg (fun g : T ⟶ C => g.val.app (op V) x)
      (nativeD5OriginalSameUExtInclusion_fst K T c)).trans
        (nativeD5OriginalCechModuleAugmentation_sections K T V x)
  calc
    _ = r.val.app (op V) (f.val.app (op V) (i.val.app (op V) x)) := rfl
    _ = r.val.app (op V) z := congrArg (fun t : NativeD5OriginalCechSectionSlots K T V 0 =>
      r.val.app (op V) t) h
    _ = z s := nativeD5OriginalCechProductProjection_sections K T 0 s V z
    _ = _ := nativeD5OriginalCechSectionAugmentation_apply K T V x s

#print axioms nativeD5OriginalSameUExtAnchorFirstProjection
#print axioms nativeD5OriginalSameUExtAnchorFirstProjection_inclusion_sections
end HigherReconstruction.D5ActualAffine
end
