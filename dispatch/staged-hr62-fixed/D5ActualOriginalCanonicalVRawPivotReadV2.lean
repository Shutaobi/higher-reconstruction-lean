import D5ActualOriginalCanonicalVFrameRead
import HROriginalKMPublishedOldRawFiveGenerators
import D5GeoKMUniversalOriginalWholeRawVPivotCover

/-! Read each original projective coordinate of the raw V-frame via
its named whole native pivot. First V coordinate is still the literal
old chart parameter, not the completed residue representative. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMRawAllExactPullbacks HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveCoords
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualCanonicalVRawFrame (r : Fin 5) : OriginalPublishedFrameIndex :=
  (true, actualOriginalVFrameOfPivot r)

def actualCanonicalVRawPivotRead (r : Fin 5) :
    OriginalRawFrameClosureRing K (actualCanonicalVRawFrame r).1 (actualCanonicalVRawFrame r).2 →+* EAt K r :=
  (actualCanonicalVFrameToPivotRead K r).comp
    (originalWholeRawVNormalizedEquiv K (actualOriginalVFrameOfPivot r)).toRingHom

theorem actualCanonicalVRawPivotRead_from_raw (r : Fin 5) (x : FirstOriginalReciprocalRawFour K) :
    actualCanonicalVRawPivotRead K r (rawOriginalQuotientRead K (actualCanonicalVRawFrame r) x) =
      actualCanonicalVFrameToPivotRead K r
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r)))
          (firstVWholeRawFrameNormalizedMap K x)) := by
  let f := actualOriginalVFrameOfPivot r
  change actualCanonicalVFrameToPivotRead K r
    (originalWholeRawVNormalizedEquiv K f (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) x)) = _
  exact congrArg (actualCanonicalVFrameToPivotRead K r) (originalWholeRawVNormalizedEquiv_mk K f x)

theorem actualCanonicalVRawPivotRead_residual (r : Fin 5) (j : Fin 4) :
    actualCanonicalVRawPivotRead K r
      (rawOriginalQuotientRead K (actualCanonicalVRawFrame r) (ambientMarkedSlot K (some j))) =
      projectiveValueAt K r j := by
  rw [actualCanonicalVRawPivotRead_from_raw]
  change actualCanonicalVFrameToPivotRead K r (Ideal.Quotient.mk _
    (MvPolynomial.map (firstVRawToOldV K) (MvPolynomial.X j))) = _
  rw [MvPolynomial.map_X, actualCanonicalVFrameToPivotRead_X]

theorem actualCanonicalVRawPivotRead_first (r : Fin 5) :
    actualCanonicalVRawPivotRead K r
      (rawOriginalQuotientRead K (actualCanonicalVRawFrame r) (ambientMarkedSlot K none)) =
      eAtCoeff K r (MvPolynomial.X none) := by
  rw [actualCanonicalVRawPivotRead_from_raw]
  change actualCanonicalVFrameToPivotRead K r (Ideal.Quotient.mk _
    (MvPolynomial.map (firstVRawToOldV K) (MvPolynomial.C (firstFullWireRatio K)))) = _
  rw [MvPolynomial.map_C, firstFullWireRatio, firstVRawToOldV_C, firstVBase_read_U,
    actualCanonicalVFrameToPivotRead_C]
  change oldToResidual K r (oldVCoeff K (MvPolynomial.X none)) = _
  exact oldToResidual_C K r (MvPolynomial.X none)

#print axioms actualCanonicalVRawPivotRead_from_raw
#print axioms actualCanonicalVRawPivotRead_residual
#print axioms actualCanonicalVRawPivotRead_first
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
end
