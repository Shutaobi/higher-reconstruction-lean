import HROriginalKMRawAmbientFiveFlip
import Mathlib.Data.Fintype.BigOperators

/-! The actual original frame labels exhaust the homogeneous
Segre coordinates, with the first factor still at none and
all four residual factors at their original some indices. -/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open HROriginalRawAmbientFiveFlip

def originalRawFrameMarksEquiv : RawOriginalProjectiveFrame ≃ (Option (Fin 4) → Bool) where
  toFun := frameMarks
  invFun := fun k => ⟨k none, fun j => k (some j)⟩
  left_inv := by
    intro a
    cases a
    rfl
  right_inv := by
    intro k
    funext j
    cases j <;> rfl

theorem originalRawSegreLabels_card :
    Fintype.card (Option (Fin 4) → Bool) = 32 := by
  simp [Fintype.card_fun]

#print axioms originalRawFrameMarksEquiv
#print axioms originalRawSegreLabels_card

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
