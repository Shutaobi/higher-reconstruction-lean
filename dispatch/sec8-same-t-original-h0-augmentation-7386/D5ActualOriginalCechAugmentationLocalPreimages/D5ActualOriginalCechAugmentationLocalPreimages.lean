import D5ActualOriginalCechAnchoredSectionLifts
import D5ActualOriginalCechSectionMapsOpenNaturality
import D5ActualOriginalFirstOrderedAtlas

/-! A closed actual degree-zero product section restricts to an
augmentation image at each chart of the original ordered atlas.
This degree-zero statement does not imply positive vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechSectionAugmentation_preimageOnAtlas
    (V : (literalSixChartScheme K).Opens) (c : NativeD5OriginalCechSectionSlots K T V 0)
    (closed : nativeD5OriginalCechSectionDifferential K T V 0 c = 0) (a : Fin 6) :
    let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
    ∃ x : chartSections W T, nativeD5OriginalCechSectionAugmentation K T W x =
      nativeD5OriginalCechSectionOpenRestriction K T (inf_le_left : W ≤ V) 0 c := by
  let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let h : W ≤ V := inf_le_left
  let k : W ≤ nativeD5OriginalSixOrderedAtlas K a := inf_le_right
  let z := nativeD5OriginalCechSectionOpenRestriction K T h 0 c
  have e : nativeD5OriginalCechSectionDifferential K T W 0 z = 0 :=
    (nativeD5OriginalCechSectionDifferential_openRestriction K T h 0 c).symm.trans
      ((congrArg (fun w => nativeD5OriginalCechSectionOpenRestriction K T h 1 w) closed).trans
        (map_zero (nativeD5OriginalCechSectionOpenRestriction K T h 1)))
  exact ⟨nativeD5OriginalCechAnchorH_zero K T W a k z,
    nativeD5OriginalCechAnchored_degreeZero_lift K T W a k z e⟩

#print axioms nativeD5OriginalCechSectionAugmentation_preimageOnAtlas
end HigherReconstruction.D5ActualAffine
end
