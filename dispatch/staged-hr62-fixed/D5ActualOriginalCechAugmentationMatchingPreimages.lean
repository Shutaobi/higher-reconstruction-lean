import D5ActualOriginalCechSectionRestrictionComposition
import D5ActualOriginalCechAugmentationSectionInjective

/-! Two local sections whose augmentations read the same original
cochain agree on their actual intersection. The overlap read is a
consequence of the original augmentation's injectivity, not a
hypothesis on arbitrary chosen inverse maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechAugmentation_matchingPreimages
    {V A B : (literalSixChartScheme K).Opens} (ha : A ≤ V) (hb : B ≤ V)
    (c : NativeD5OriginalCechSectionSlots K T V 0) (x : chartSections A T) (y : chartSections B T)
    (hx : nativeD5OriginalCechSectionAugmentation K T A x =
      nativeD5OriginalCechSectionOpenRestriction K T ha 0 c)
    (hy : nativeD5OriginalCechSectionAugmentation K T B y =
      nativeD5OriginalCechSectionOpenRestriction K T hb 0 c) :
    nativeActualSectionsRestriction A (A ⊓ B) inf_le_left T x =
      nativeActualSectionsRestriction B (A ⊓ B) inf_le_right T y := by
  let a : A ⊓ B ≤ A := inf_le_left
  let b : A ⊓ B ≤ B := inf_le_right
  apply nativeD5OriginalCechSectionAugmentation_injective K T (A ⊓ B)
  calc
    _ = nativeD5OriginalCechSectionOpenRestriction K T a 0
          (nativeD5OriginalCechSectionAugmentation K T A x) :=
      (nativeD5OriginalCechSectionAugmentation_openRestriction K T a x).symm
    _ = nativeD5OriginalCechSectionOpenRestriction K T a 0
          (nativeD5OriginalCechSectionOpenRestriction K T ha 0 c) :=
      congrArg (fun z => nativeD5OriginalCechSectionOpenRestriction K T a 0 z) hx
    _ = nativeD5OriginalCechSectionOpenRestriction K T (a.trans ha) 0 c :=
      nativeD5OriginalCechSectionOpenRestriction_comp K T ha a 0 c
    _ = nativeD5OriginalCechSectionOpenRestriction K T b 0
          (nativeD5OriginalCechSectionOpenRestriction K T hb 0 c) :=
      (nativeD5OriginalCechSectionOpenRestriction_comp K T hb b 0 c).symm
    _ = nativeD5OriginalCechSectionOpenRestriction K T b 0
          (nativeD5OriginalCechSectionAugmentation K T B y) :=
      congrArg (fun z => nativeD5OriginalCechSectionOpenRestriction K T b 0 z) hy.symm
    _ = _ := nativeD5OriginalCechSectionAugmentation_openRestriction K T b y

#print axioms nativeD5OriginalCechAugmentation_matchingPreimages
end HigherReconstruction.D5ActualAffine
end
