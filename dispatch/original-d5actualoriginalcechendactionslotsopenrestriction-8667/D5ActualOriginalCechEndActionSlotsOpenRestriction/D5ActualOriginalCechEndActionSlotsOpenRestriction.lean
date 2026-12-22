import D5ActualOriginalCechEndActionDifferential
import D5ActualOriginalCechSectionOpenRestriction

/-! The literal End-cochain action commutes with restriction of the
test open, including restriction of its section argument. This is
independent of closedness, anchors, or degree-one vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechEndActionSlots_openRestriction
    {V W : (literalSixChartScheme K).Opens} (h : W ≤ V) (n : ℕ)
    (z : chartSections V T)
    (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V n) :
    nativeD5OriginalCechSectionOpenRestriction K T h n
        (nativeD5OriginalCechEndActionSlots K T V n z b) =
      nativeD5OriginalCechEndActionSlots K T W n (nativeActualSectionsRestriction V W h T z)
        (nativeD5OriginalCechSectionOpenRestriction K (nativeActualMeetEndModuleSheaf T) h n b) := by
  funext s
  let U := nativeD5OriginalCechWindow K V s.val
  let Z := nativeD5OriginalCechWindow K W s.val
  let k : Z ≤ U := inf_le_inf h le_rfl
  let E := nativeActualMeetEndModuleSheaf T
  let f : End (nativeActualMeetCoefficientSheaf U T) := b s
  let g : End (nativeActualMeetCoefficientSheaf Z T) := nativeActualMeetEndRestrict U Z k T f
  let z' := nativeActualSectionsRestriction V W h T z
  have hg : (nativeD5OriginalCechSectionOpenRestriction K E h n b s :
      End (nativeActualMeetCoefficientSheaf Z T)) = g :=
    (nativeD5OriginalCechCoefficientOpenRestriction_read K E h s.val (b s)).trans
      (nativeActualMeetEndModuleSheaf_restrict T k f)
  have hz : nativeActualSectionsRestriction V Z (k.trans inf_le_left) T z =
      nativeActualSectionsRestriction W Z inf_le_left T z' :=
    nativeActualSectionsRestriction_comp_apply V W Z h inf_le_left T z
  let a := nativeActualMeetEndValueAtRestrictedSection V U inf_le_left T z
  let a' := nativeActualMeetEndValueAtRestrictedSection W Z inf_le_left T z'
  let e := nativeActualMeetInsideEndRead Z Z le_rfl T g
  calc
    _ = nativeActualSectionsRestriction U Z k T (a f) :=
      nativeD5OriginalCechCoefficientOpenRestriction_read K T h s.val (a f)
    _ = nativeActualMeetEndValueAtRestrictedSection V Z (k.trans inf_le_left) T z g :=
      nativeActualMeetEndValueAtRestrictedSection_natural V U Z inf_le_left k T z f
    _ = e (nativeActualSectionsRestriction V Z (k.trans inf_le_left) T z) :=
      nativeActualMeetEndValueAtRestrictedSection_apply V Z (k.trans inf_le_left) T z g
    _ = e (nativeActualSectionsRestriction W Z inf_le_left T z') :=
      congrArg (fun x : chartSections Z T => e x) hz
    _ = a' g := (nativeActualMeetEndValueAtRestrictedSection_apply W Z inf_le_left T z' g).symm
    _ = _ := congrArg (fun q : End (nativeActualMeetCoefficientSheaf Z T) => a' q) hg.symm

#print axioms nativeD5OriginalCechEndActionSlots_openRestriction
end HigherReconstruction.D5ActualAffine
end
