import D5ActualOriginalSameUExtTwistOnPairs
import D5ActualOriginalCechSectionOpenRestriction

/-! The literal twisted face of the same U commutes with arbitrary
test-open restrictions: use the genuine earlier coefficient face
and the genuine inside End evaluation on that same pair. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)

theorem nativeD5OriginalSameUExtEarlierFaceRead_restrict
    (y : NativeD5OriginalCechSectionSlots K T V 0) (s : Intersection 6 1) :
    (nativeD5OriginalCechCoefficientOpenRestriction K T h s.val
      (nativeD5OriginalSameUExtEarlierFaceRead K T V y s) :
        chartSections (nativeD5OriginalCechWindow K W s.val) T) =
      nativeD5OriginalSameUExtEarlierFaceRead K T W
        (nativeD5OriginalCechSectionOpenRestriction K T h 0 y) s := by
  let i := nativeD5OriginalSameUExtEarlierFace s
  exact nativeD5OriginalCechCoefficientFace_openRestriction K T h
    (Finset.erase_subset i.val s.val) (y (face s i))

theorem nativeD5OriginalSameUExtTwist_restrict
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (y : NativeD5OriginalCechSectionSlots K T V 0) :
    nativeD5OriginalCechSectionOpenRestriction K T h 1 (nativeD5OriginalSameUExtTwist K T c V y) =
      nativeD5OriginalSameUExtTwist K T c W (nativeD5OriginalCechSectionOpenRestriction K T h 0 y) := by
  funext s
  let A := nativeD5OriginalCechWindow K ⊤ s.val
  let B := nativeD5OriginalCechWindow K V s.val
  let C := nativeD5OriginalCechWindow K W s.val
  let hB : B ≤ A := nativeD5OriginalSameUExtPairWindow_le K le_top s
  let hC : C ≤ B := nativeD5OriginalSameUExtPairWindow_le K h s
  let f := nativeD5OriginalSameUExtPairEnd K T c s
  let u := nativeActualMeetInsideEndRead A B hB T f
  let v := nativeActualMeetInsideEndRead A C (hC.trans hB) T f
  let r (x : chartSections B T) := nativeActualSectionsRestriction B C hC T x
  let a := nativeD5OriginalSameUExtEarlierFaceRead K T V y s
  have hr (x : chartSections B T) :
      (nativeD5OriginalCechCoefficientOpenRestriction K T h s.val x : chartSections C T) = r x :=
    nativeD5OriginalCechCoefficientOpenRestriction_read K T h s.val x
  change nativeD5OriginalCechCoefficientOpenRestriction K T h s.val (u a) =
    v (nativeD5OriginalSameUExtEarlierFaceRead K T W
      (nativeD5OriginalCechSectionOpenRestriction K T h 0 y) s)
  calc
    _ = r (u a) := hr (u a)
    _ = v (r a) := (nativeActualMeetInsideEndRead_natural A B C hB hC T f a).symm
    _ = v (nativeD5OriginalCechCoefficientOpenRestriction K T h s.val a) :=
      congrArg v (hr a).symm
    _ = _ := congrArg v (nativeD5OriginalSameUExtEarlierFaceRead_restrict K T h y s)

#print axioms nativeD5OriginalSameUExtEarlierFaceRead_restrict
#print axioms nativeD5OriginalSameUExtTwist_restrict
end HigherReconstruction.D5ActualAffine
end
