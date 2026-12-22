import D5GeoKMUniversalOriginalWholeRawVPivotDenseRead
import D5GeoKMUniversalOriginalRawFrameActualDenseSpecOpen

/-! Descend exact equality on original ambient polynomials to the same
actual whole raw quotient and preserve its native dense arrow. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawVPivotDenseClosingAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawVPivotDenseClosingQuotRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))
local instance rawVPivotDenseClosingStartRing (r : Fin 5) (J : Finset (Fin 4)) :
    CommRing (SwitchedPivot K r J) :=
  inferInstanceAs (CommRing (Localization.Away (pivotSwitchDenominator K r J)))
local instance rawVPivotDenseClosingEndRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

theorem originalWholeRawVPivotToOldDense_commutes (f : Fin 4 → Bool) (r : Fin 5) :
    (originalWholeRawVPivotToOldDense K f r).comp (originalWholeRawVPivotRead K f r) =
      originalRawDenseNativeRingRead K true f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalWholeRawVPivotToOldDense K f r
      (originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
    (firstOriginalVFrameCommon_read K f).kerLift (Ideal.Quotient.mk (RingHom.ker (firstOriginalVFrameCommon_read K f)) a)
  rw [RingHom.kerLift_mk]
  exact originalWholeRawVPivotToOldDense_reads K f r a

#print axioms originalWholeRawVPivotToOldDense_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
