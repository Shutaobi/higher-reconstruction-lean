import HigherReconstruction.HR67OriginalNativeFirstSurvivingEmptyRead
import HigherReconstruction.HR67OriginalNativeShortMissEndpoints

/-! The original surviving short paths retain their actual
start and word. In particular their only empty path is the
literal empty path at some (). -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
variable {J : Type} (q : GradedQuiver (Option Unit) J)

private theorem nativePath_eq_of_start_arrows {I A : Type} {Q : GradedQuiver I A}
    {p r : Q.Path} (hv : p.start = r.start) (hw : p.arrows = r.arrows) : p = r := by
  cases p with
  | mk v w hc =>
    cases r with
    | mk v' w' hc' =>
      change v = v' at hv
      change w = w' at hw
      cases hv
      cases hw
      rfl

theorem originalNativeFirstSurvivingPath_ext (p r : OriginalNativeFirstSurvivingPath q)
    (hv : p.val.val.val.start = r.val.val.val.start)
    (hw : p.val.val.val.arrows = r.val.val.val.arrows) : p = r :=
  Subtype.ext (Subtype.ext (Subtype.ext (nativePath_eq_of_start_arrows hv hw)))

theorem originalNativeFirstSurvivingEmpty_eq_of_nil (p : OriginalNativeFirstSurvivingPath q)
    (hp : p.val.val.val.arrows = []) : p = originalNativeFirstSurvivingEmpty q := by
  apply originalNativeFirstSurvivingPath_ext q
  · exact ((originalNativeFirstShort_missNone_iff q p.val).mp p.property).1
  · exact hp

#print axioms originalNativeFirstSurvivingPath_ext
#print axioms originalNativeFirstSurvivingEmpty_eq_of_nil
end HigherReconstruction.PCDual.GZ.Literal
