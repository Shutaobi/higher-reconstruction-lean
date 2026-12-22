import D5ActualOriginalEndSheafTopSlots
import D5ActualOriginalCechTopWindowSquares
import D5ActualMeetTopEndRingEquiv
import D5ActualOriginalCechAnchorAugmentedMinusOne
import D5ActualCechOriginalAugmentationAlg

/-! The sheaf augmentation on the same T at the original global
open, compared to the old End algebra augmented by chart evaluation.
The top source is the true sheaf End, not End of top sections of T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

theorem nativeD5OriginalEndSheafTopSlotsAddEquiv_augmentation
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i)) (f : End T) :
    let E := nativeActualMeetEndModuleSheaf T
    let U := nativeD5OriginalSixOrderedAtlas K
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    nativeD5OriginalEndSheafTopSlotsAddEquiv K a T point 0
      (nativeD5OriginalCechSectionAugmentation K E ⊤ (nativeActualMeetTopEndRingEquiv T f)) =
      nativeActualCechOriginalAugmentation T U a f := by
  let E := nativeActualMeetEndModuleSheaf T
  let U := nativeD5OriginalSixOrderedAtlas K
  let Z : (literalSixChartScheme K).Opens := ⊤
  let g := nativeActualMeetTopEndRingEquiv T f
  funext s
  let W := nativeAtlasFiniteIntersection U s.val
  have read : nativeD5OriginalCechTopWindowAddEquiv K E s.val
      (nativeD5OriginalCechSectionAugmentation K E Z g s) =
      nativeActualMeetEndRestrict Z W le_top T g :=
    (nativeD5OriginalCechTopWindowAddEquiv_augmentationLeg K E s.val g).trans
      (nativeActualMeetEndModuleSheaf_restrict T (show W ≤ Z from le_top) g)
  change nativeActualMeetInsideEndRead W W le_rfl T
      (nativeD5OriginalCechTopWindowAddEquiv K E s.val
        (nativeD5OriginalCechSectionAugmentation K E Z g s)) = evalLinear W T f
  calc
    _ = nativeActualMeetInsideEndRead W W le_rfl T
        (nativeActualMeetEndRestrict Z W le_top T g) :=
      congrArg (nativeActualMeetInsideEndRead W W le_rfl T) read
    _ = nativeActualMeetInsideEndRead Z W le_top T g :=
      nativeActualMeetEndRestrict_insideRead Z W W le_top le_rfl T g
    _ = _ := nativeActualMeetTopEndRingEquiv_insideRead T W f

#print axioms nativeD5OriginalEndSheafTopSlotsAddEquiv_augmentation
end HigherReconstruction.D5ActualAffine
end
