import D5ActualOriginalEndSheafTopPositiveCoh
import D5ActualOriginalCechStacksOrderedIndex
import D5ActualOriginalCechSectionRestrictionLinear
import D5ActualOriginalCechMeetEndFaceRead

/-! The twisting term for the old self-extension, on every actual
test open: restrict the earlier singleton of the actual pair, and
then apply the actual End(T) pair section inside that very window.
This does not yet construct a whole sheaf or assume a cocycle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalSameUExtPairWindow_le
    {V W : (literalSixChartScheme K).Opens} (h : V ≤ W) (s : Intersection 6 1) :
    nativeD5OriginalCechWindow K V s.val ≤ nativeD5OriginalCechWindow K W s.val :=
  inf_le_inf h le_rfl

def nativeD5OriginalSameUExtPairEnd
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (s : Intersection 6 1) :
    End (nativeActualMeetCoefficientSheaf (nativeD5OriginalCechWindow K ⊤ s.val) T) :=
  c s

abbrev nativeD5OriginalSameUExtEarlierFace (s : Intersection 6 1) : Face s.val :=
  nativeCechStacksFace s (1 : Fin 2)

def nativeD5OriginalSameUExtEarlierFaceRead
    (V : (literalSixChartScheme K).Opens)
    (y : NativeD5OriginalCechSectionSlots K T V 0) (s : Intersection 6 1) :
    chartSections (nativeD5OriginalCechWindow K V s.val) T :=
  nativeD5OriginalCechSectionRestrictions K T V s.val (nativeD5OriginalSameUExtEarlierFace s)
    (y (face s (nativeD5OriginalSameUExtEarlierFace s)))

def nativeD5OriginalSameUExtTwist
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (V : (literalSixChartScheme K).Opens)
    (y : NativeD5OriginalCechSectionSlots K T V 0) : NativeD5OriginalCechSectionSlots K T V 1 :=
  fun s => nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val)
    (nativeD5OriginalCechWindow K V s.val) (nativeD5OriginalSameUExtPairWindow_le K le_top s) T
    (nativeD5OriginalSameUExtPairEnd K T c s) (nativeD5OriginalSameUExtEarlierFaceRead K T V y s)

#print axioms nativeD5OriginalSameUExtPairEnd
#print axioms nativeD5OriginalSameUExtEarlierFaceRead
#print axioms nativeD5OriginalSameUExtTwist
end HigherReconstruction.D5ActualAffine
end
