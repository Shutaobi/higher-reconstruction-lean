import D5GeoKMUniversalOriginalWholeRawVPivotPrincipal
import D5GeoKMUniversalOriginalVFramePivotDenseCore

/-! Exact canonical old common reading of a named pivot. All three
concrete localization rings are pinned before making the composite. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance wholeRawVPivotDenseMiddleRing : CommRing (OldVDense K) :=
  inferInstanceAs (CommRing (Localization.Away (oldVProduct K)))
local instance wholeRawVPivotDenseEndRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance wholeRawVPivotDenseStartRing (r : Fin 5) (J : Finset (Fin 4)) :
    CommRing (SwitchedPivot K r J) :=
  inferInstanceAs (CommRing (Localization.Away (pivotSwitchDenominator K r J)))

def originalWholeRawVPivotToOldDense (f : Fin 4 → Bool) (r : Fin 5) :
    SwitchedPivot K r (actualOriginalVChangingSlots f r) →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (localizedResidualSigma K r (actualOriginalVChangingSlots f r))

#print axioms originalWholeRawVPivotToOldDense

theorem originalVPivotReadDense_onNormalized (f : Fin 4 → Bool) (r : Fin 5) (a : ResidualAmbient K) :
    originalWholeRawVPivotToOldDense K f r
      (localizedAmbientPivotRead K r (actualOriginalVChangingSlots f r) (originalVFramePivotLocalizedAmbient K f r a)) =
      exactOldVDenseURead K (actualOriginalVFrameRead K f a) :=
  congrArg (exactOldVDenseURead K) (originalVFramePivotLocalizedAmbient_oldDense K f r a)

#print axioms originalVPivotReadDense_onNormalized

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
