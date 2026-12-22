import D5ActualMeetEndValueAtRestrictedSection
import D5ActualMeetEndGenuineRestrictFace

/-! The additive evaluation of a genuine meet endomorphism at one
fixed section respects the actual nested open restrictions, both
on the endomorphism and on that very section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}}

theorem nativeActualMeetEndValueAtRestrictedSection_natural
    (V W Z : X.Opens) (h : W ≤ V) (k : Z ≤ W) (T : X.Modules)
    (z : chartSections V T) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualSectionsRestriction W Z k T (nativeActualMeetEndValueAtRestrictedSection V W h T z f) =
      nativeActualMeetEndValueAtRestrictedSection V Z (k.trans h) T z
        (nativeActualMeetEndRestrict W Z k T f) := by
  rw [nativeActualMeetEndValueAtRestrictedSection_apply,
    nativeActualMeetEndValueAtRestrictedSection_apply]
  let x := nativeActualSectionsRestriction V W h T z
  let y := nativeActualSectionsRestriction V Z (k.trans h) T z
  change _ = nativeActualMeetInsideEndRead Z Z le_rfl T (nativeActualMeetEndRestrict W Z k T f) y
  rw [nativeActualMeetEndRestrict_insideRead W Z Z k le_rfl T f]
  have hy : y = nativeActualSectionsRestriction W Z k T x :=
    nativeActualSectionsRestriction_comp_apply V W Z h k T z
  rw [hy]
  exact (nativeActualMeetInsideEndRead_natural W W Z le_rfl k T f x).symm

#print axioms nativeActualMeetEndValueAtRestrictedSection_natural
end HigherReconstruction.D5ActualAffine
end
