import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

/-! The exact open-to-compact coordinate entrance for the original
ordered half-plane chamber: all retained factors can be read directly
from the actual raw doubled points. The global positive real affine
centering used to define the native ellipsoid tuple does not alter
any labelled relative coordinate. This is used at a real-face collar
where a mixed retained subset has a surviving nonzero raw scale. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

theorem cf31ARRTWOpenEllipsoid_rawRead31 {b m : ℕ}
    (U : CFConfPlus31 ℝ b m) (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    (cf31ARRTWOpenEllipsoid31 U S).val j =
      cf31ARRTWClusterShape31 S.val (cf31DoubleOpenPoint U) j.val :=
  (cf31ARRTWOpenEllipsoid_at31 U S j).trans
    (cf31ARRTWOpenClusterToRaw31 U S.val ⟨j.val,j.property⟩ j.val)

#print axioms cf31ARRTWOpenEllipsoid_rawRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
