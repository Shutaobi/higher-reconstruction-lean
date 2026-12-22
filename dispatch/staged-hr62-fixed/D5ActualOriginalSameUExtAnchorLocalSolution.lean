import D5ActualOriginalSameUExtTwistOnAugmentation
import D5ActualOriginalCechEndActionDifferential
import D5ActualOriginalCechAnchoredSectionLifts
import D5ActualOriginalCechSectionMapsOpenNaturality
import D5ActualOriginalCechSectionAugmentationZero

/-! Local solutions of the actual twisted matrix equations on
V contained in one of the original charts. The first coordinate
is obtained from the existing anchored homotopy on the same End
sheaf, evaluated at restrictions of the same T section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalSameUExtTwistedBlock_anchoredSolutions
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (z : chartSections V T) :
    ∃ x : NativeD5OriginalCechSectionSlots K T V 0,
      nativeD5OriginalCechSectionDifferential K T V 0 x =
        nativeD5OriginalSameUExtTwist K T c V (nativeD5OriginalCechSectionAugmentation K T V z) ∧
      nativeD5OriginalCechSectionDifferential K T V 0
        (nativeD5OriginalCechSectionAugmentation K T V z) = 0 := by
  let E := nativeActualMeetEndModuleSheaf T
  let l : V ≤ ⊤ := le_top
  let e := nativeD5OriginalCechSectionOpenRestriction K E l 1 c
  have he : nativeD5OriginalCechSectionDifferential K E V 1 e = 0 :=
    (nativeD5OriginalCechSectionDifferential_openRestriction K E l 1 c).symm.trans
      ((congrArg (fun w => nativeD5OriginalCechSectionOpenRestriction K E l 2 w) closed).trans
        (map_zero (nativeD5OriginalCechSectionOpenRestriction K E l 2)))
  let b := nativeD5OriginalCechAnchorH_positive K E V a h 0 e
  have hb : nativeD5OriginalCechSectionDifferential K E V 0 b = e :=
    nativeD5OriginalCechAnchored_positive_lift K E V a h 0 e he
  refine ⟨nativeD5OriginalCechEndActionSlots K T V 0 z b, ?_, ?_⟩
  · exact (nativeD5OriginalCechEndAction_differential K T V 0 z b).trans
      ((congrArg (fun w => nativeD5OriginalCechEndActionSlots K T V 1 z w) hb).trans
        (funext (fun s => (nativeD5OriginalSameUExtTwist_onAugmentation K T V c z s).symm)))
  · exact DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K T V) z

#print axioms nativeD5OriginalSameUExtTwistedBlock_anchoredSolutions
end HigherReconstruction.D5ActualAffine
end
