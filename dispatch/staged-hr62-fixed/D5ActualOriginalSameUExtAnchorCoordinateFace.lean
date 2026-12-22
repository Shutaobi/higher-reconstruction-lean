import D5ActualOriginalSameUExtAnchorInclusionRetract
import D5ActualOriginalCechCoefficientFaceComposition

/-! Restrict the actual first singleton coordinate of an arbitrary
twisted section along the literal inclusion into a larger face.
It is the actual augmentation of its anchor coordinate, on the
same chosen T. No closedness or global split is needed. -/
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

theorem nativeD5OriginalSameUExtAnchorCoordinate_face
    (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (t : Finset (Fin 6)) (p : (nativeD5OriginalCechAnchorSingletonIndex a).val ⊆ t)
    (w : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c)) :
    let x : NativeD5OriginalCechSectionSlots K T V 0 :=
      (nativeD5OriginalSameUExtTwistedKernel_fst K T c).val.app (op V) w
    (nativeD5OriginalCechCoefficientFace K T p).val.app (op V)
        (x (nativeD5OriginalCechAnchorSingletonIndex a)) =
      (nativeD5OriginalCechAugmentationLeg K T t).val.app (op V)
        (nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha w) := by
  let s := nativeD5OriginalCechAnchorSingletonIndex a
  let A := nativeD5OriginalCechCoefficientSheaf K T s.val
  let f := nativeD5OriginalSameUExtTwistedKernel_fst K T c
  let x : NativeD5OriginalCechSectionSlots K T V 0 := f.val.app (op V) w
  let r := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha w
  let e := nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a ha
  let F := nativeD5OriginalCechCoefficientFace K T p
  have h₁ : e r = (nativeD5OriginalCechProductProjection K T 0 s).val.app (op V) x :=
    nativeD5OriginalSameUExtAnchorInclusionRetract_read K T c V a ha w
  have h₂ : x s = e r :=
    (h₁.trans (nativeD5OriginalCechProductProjection_sections K T 0 s V x)).symm
  have hr : e r = (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V) r := rfl
  calc
    _ = F.val.app (op V) (e r) :=
      congrArg (fun z : chartSections V A => F.val.app (op V) z) h₂
    _ = F.val.app (op V) ((nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V) r) :=
      congrArg (fun z : chartSections V A => F.val.app (op V) z) hr
    _ = _ := nativeD5OriginalCechCoefficientFace_comp_augmentationLeg K T V p r

#print axioms nativeD5OriginalSameUExtAnchorCoordinate_face
end HigherReconstruction.D5ActualAffine
end
