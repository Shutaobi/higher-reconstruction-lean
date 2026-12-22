import D5GeoKMOriginalRawUClosedVFormalLift
import D5GeoKMOriginalRawUUPuNamedComplement
import D5GeoKMUniversalSixthActualAlternateCommonClassification

/-! The exact condition on original f is scheme-theoretic: a
nonboundary u frame admits no map with V=0 to a nonzero ring.
This remains true over nonreduced test rings, without replacing
the whole original chart by its reciprocal open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance closedVBoundaryAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance closedVBoundaryRawRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

theorem originalRawUClosedV_actual_read (f : Fin 4 → Bool) :
    originalWholeRawUSixthPuRead K f (originalWholeRawU_V K f) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
        (oldUBaseToPu K (oldUV K)) := by
  have h := originalWholeRawUSixthPuRead_C K f (MvPolynomial.C (oldUV K))
  rw [firstURawToChart_C] at h
  exact h

private theorem originalRawUClosedV_alt_V_unit (f : Fin 4 → Bool) (h : ¬ originalRawSixthBoundaryFrame f) :
    IsUnit (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
      (oldUBaseToPu K (oldUV K))) := by
  let flip := actualSixthRelativeFrameFlip f
  have hz : sixthActualAlternateVExponent flip ≠ 0 :=
    fun hc => h ((originalRawSixthBoundaryFrame_exponent_zero f).mp hc)
  let e := sixthActualAlternateCommonEquiv K flip hz
  let V := oldUBaseToPu K (oldUV K)
  have he : e (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) V) = oldUPrincipalVRead K V :=
    sixthActualAlternateToCommon_base K flip V
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipalV K) V).map e.symm.toRingHom
  change IsUnit (e.symm (oldUPrincipalVRead K V)) at hu
  rw [← he, RingEquiv.symm_apply_apply] at hu
  exact hu

theorem originalRawUClosedV_nonboundary_zero (f : Fin 4 → Bool) (h : ¬ originalRawSixthBoundaryFrame f)
    {T : Type v} [CommRing T] (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0) : (0 : T) = 1 := by
  have hu := (originalRawUClosedV_alt_V_unit K f h).map (originalRawUClosedVAlternateLift K f φ hV)
  rw [← originalRawUClosedV_actual_read, originalRawUClosedVAlternateLift_read, hV] at hu
  obtain ⟨w, hw⟩ := hu
  calc
    (0 : T) = (↑w : T) * ↑w⁻¹ := by rw [hw, zero_mul]
    _ = 1 := by simp

#print axioms originalRawUClosedV_actual_read
#print axioms originalRawUClosedV_nonboundary_zero

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
