import D5ActualOriginalSameUExtTwistOnPairs
import D5ActualOriginalCechCoefficientFaceComposition
import D5ActualOriginalCechAnchorAugmentedMinusOne

/-! Inside the actual original overlap, the twist of an augmented
T section is the restriction of the given genuine pair endomorphism
applied to that same section. Keep both genuine opens visible. -/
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

theorem nativeD5OriginalSameUExtTwist_insidePairRead
    (s : Intersection 6 1) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ s.val) (z : chartSections V T) :
    let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
    nativeD5OriginalSameUExtTwist K T c V (nativeD5OriginalCechSectionAugmentation K T V z) s =
      nativeActualMeetSectionsIncl Ω V T
        (nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T (c s) z) := by
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  let B := nativeD5OriginalCechWindow K V s.val
  let l : B ≤ V := inf_le_left
  let k : B ≤ W := nativeD5OriginalSameUExtPairWindow_le K le_top s
  let f := nativeD5OriginalSameUExtPairEnd K T c s
  let i := nativeD5OriginalSameUExtEarlierFace s
  have hy : nativeD5OriginalSameUExtEarlierFaceRead K T V
      (nativeD5OriginalCechSectionAugmentation K T V z) s =
        nativeActualSectionsRestriction V B l T z :=
    (nativeD5OriginalCechCoefficientFace_comp_augmentationLeg K T V (Finset.erase_subset i.val s.val) z).trans
      (nativeD5OriginalCechAugmentationLeg_sections K T s.val V z)
  calc
    _ = nativeActualMeetInsideEndRead W B k T f (nativeActualSectionsRestriction V B l T z) :=
      congrArg (fun x => nativeActualMeetInsideEndRead W B k T f x) hy
    _ = _ := nativeActualMeetInsideEndRead_natural W V B h l T f z

#print axioms nativeD5OriginalSameUExtTwist_insidePairRead
end HigherReconstruction.D5ActualAffine
end
