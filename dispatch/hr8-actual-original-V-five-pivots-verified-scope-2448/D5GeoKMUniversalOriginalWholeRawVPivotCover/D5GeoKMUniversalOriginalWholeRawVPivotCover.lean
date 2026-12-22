import D5GeoKMUniversalOriginalRawWholeVToCommonComparison
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMUniversalOriginalVFrameActualPrimeOpenCover
import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! The entire original raw v frame is its exact old normalized
frame, before any first or residual inversion. The five verified
old v pivots therefore give the same literal raw product-of-slots
principal cover at every prime, including arbitrary pullback rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient RawProjectiveMixedSwitch
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance wholeRawVPivotAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance wholeRawVPivotCutRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

omit [CharZero K] in
private theorem originalWholeRawV_same_dense_kernel (f : Fin 4 → Bool) :
    RingHom.ker (firstOriginalVFrameCommon_read K f) = RingHom.ker (firstVWholeRawFramePvURead K f) :=
  congrArg RingHom.ker (firstVWholeRawDense_original_common K f).symm

def originalWholeRawVNormalizedEquiv (f : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K true f ≃+* ActualOriginalVFrameCut K f :=
  (Ideal.quotEquivOfEq (originalWholeRawV_same_dense_kernel K f)).trans (firstVWholeRawFrameCutEquiv K f)

theorem originalWholeRawVNormalizedEquiv_mk (f : Fin 4 → Bool) (x : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVNormalizedEquiv K f (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) x) =
      ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (firstVWholeRawFrameNormalizedMap K x) := by
  change firstVWholeRawFrameCutEquiv K f
    (Ideal.quotEquivOfEq (originalWholeRawV_same_dense_kernel K f)
      (Ideal.Quotient.mk (RingHom.ker (firstOriginalVFrameCommon_read K f)) x)) = _
  rw [Ideal.quotEquivOfEq_mk]
  exact firstVWholeRawFrameCutEquiv_ambient K f x

omit [CharZero K] in
private theorem originalWholeRawVNormalizedMap_den (J : Finset (Fin 4)) :
    firstVWholeRawFrameNormalizedMap K (denominator (FirstUProduct K) J) = switchDenominator K J := by
  rw [firstVWholeRawFrameNormalizedMap, denominator, switchDenominator, map_prod]
  simp only [MvPolynomial.map_X]

def originalWholeRawVPivotDen (f : Fin 4 → Bool) (r : Fin 5) : OriginalRawFrameClosureRing K true f :=
  ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f)
    (denominator (FirstUProduct K) (actualOriginalVChangingSlots f r))

theorem originalWholeRawVNormalizedEquiv_Den (f : Fin 4 → Bool) (r : Fin 5) :
    originalWholeRawVNormalizedEquiv K f (originalWholeRawVPivotDen K f r) = actualOriginalVFramePivotDenominator K f r := by
  rw [originalWholeRawVPivotDen, originalWholeRawVNormalizedEquiv_mk, originalWholeRawVNormalizedMap_den,
    actualOriginalVFramePivotDenominator_switch]
  rfl

theorem originalWholeRawVPivotPrimeCover {A : Type v} [CommRing A] (f : Fin 4 → Bool)
    (e : OriginalRawFrameClosureRing K true f →+* A) (p : PrimeSpectrum A) :
    ∃ r : Fin 5, p ∈ PrimeSpectrum.basicOpen (e (originalWholeRawVPivotDen K f r)) := by
  let E := originalWholeRawVNormalizedEquiv K f
  obtain ⟨r, h⟩ := actualOriginalVFrame_pivot_prime_cover_pullback K f (e.comp E.symm.toRingHom) p
  refine ⟨r, ?_⟩
  change p ∈ PrimeSpectrum.basicOpen (e (E.symm (actualOriginalVFramePivotDenominator K f r))) at h
  rw [← originalWholeRawVNormalizedEquiv_Den K f r] at h
  change p ∈ PrimeSpectrum.basicOpen (e (E.symm (E (originalWholeRawVPivotDen K f r)))) at h
  simpa only [RingEquiv.symm_apply_apply] using h

#print axioms originalWholeRawVNormalizedEquiv_mk
#print axioms originalWholeRawVNormalizedEquiv_Den
#print axioms originalWholeRawVPivotPrimeCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
