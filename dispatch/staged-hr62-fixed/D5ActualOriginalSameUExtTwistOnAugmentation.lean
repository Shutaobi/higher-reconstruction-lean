import D5ActualOriginalSameUExtTwistOnPairs
import D5ActualOriginalCechEndActionFace
import D5ActualOriginalCechSectionOpenRestriction
import D5ActualOriginalCechCoefficientFaceComposition
import D5ActualOriginalCechAnchorAugmentedMinusOne

/-! On a genuine augmented section of T, the twisting face is the
action of the restriction of that very original End cocycle. It
uses the earlier original overlap projection and the same pair. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalSameUExtTwist_onAugmentation
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (z : chartSections V T) (s : Intersection 6 1) :
    nativeD5OriginalSameUExtTwist K T c V (nativeD5OriginalCechSectionAugmentation K T V z) s =
      nativeD5OriginalCechEndAction K T V s.val z
        (nativeD5OriginalCechSectionOpenRestriction K (nativeActualMeetEndModuleSheaf T) (le_top : V ≤ ⊤) 1 c s) := by
  let E := nativeActualMeetEndModuleSheaf T
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  let Z := nativeD5OriginalCechWindow K V s.val
  let l : V ≤ ⊤ := le_top
  let h : Z ≤ W := nativeD5OriginalSameUExtPairWindow_le K l s
  let f := nativeD5OriginalSameUExtPairEnd K T c s
  let y := nativeActualSectionsRestriction V Z inf_le_left T z
  let i := nativeD5OriginalSameUExtEarlierFace s
  have hy : nativeD5OriginalSameUExtEarlierFaceRead K T V
      (nativeD5OriginalCechSectionAugmentation K T V z) s = y :=
    (nativeD5OriginalCechCoefficientFace_comp_augmentationLeg K T V (Finset.erase_subset i.val s.val) z).trans
      (nativeD5OriginalCechAugmentationLeg_sections K T s.val V z)
  have hf : (nativeD5OriginalCechSectionOpenRestriction K E l 1 c s :
      End (nativeActualMeetCoefficientSheaf Z T)) = nativeActualMeetEndRestrict W Z h T f :=
    (nativeD5OriginalCechCoefficientOpenRestriction_read K E l s.val (c s)).trans
      (nativeActualMeetEndModuleSheaf_restrict T h f)
  calc
    _ = nativeActualMeetInsideEndRead W Z h T f y :=
      congrArg (fun x => nativeActualMeetInsideEndRead W Z h T f x) hy
    _ = nativeD5OriginalCechEndAction K T V s.val z (nativeActualMeetEndRestrict W Z h T f) :=
      congrArg (fun a : NativeActualEndOnOpen T Z => a y)
        (nativeActualMeetEndRestrict_insideRead W Z Z h le_rfl T f).symm
    _ = _ := congrArg (fun a => nativeD5OriginalCechEndAction K T V s.val z a) hf.symm

#print axioms nativeD5OriginalSameUExtTwist_onAugmentation
end HigherReconstruction.D5ActualAffine
end
