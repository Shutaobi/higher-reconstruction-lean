import D5GeoKMUniversalOriginalWholeURawPrimeCover
import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalOriginalRawSameSideResidualCut

/-! The two original u chart legs of a true common residual overlap
have the very same V and P_u in its shared ring. These literal two
principal opens cover every prime of the shared ring, after any
further ring map and without any first-ratio inversion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance rawUUPairCoverAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUUPairCoverCutRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K false f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K false f J))
local instance rawUUPairWholeCutRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

def originalRawUUPairRightRead (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J) :
    originalRawFrameRing K false g →+* WholeRawSameSideCut K false f J :=
  (wholeRawSameSideCutTransition K false f g J h).symm.toRingHom.comp (rawSameSideFstRing K false g J)

private theorem originalRawUUPair_reads_rawCoefficient (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) (a : FirstUProduct K) :
    originalRawUUPairRightRead K f g J h (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K g) (MvPolynomial.C a)) =
      rawSameSideFstRing K false f J (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a)) := by
  let e := wholeRawSameSideCutTransition K false f g J h
  apply e.injective
  change e (e.symm (rawSameSideFstRing K false g J
      (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K false g) (MvPolynomial.C a)))) =
    e (rawSameSideFstRing K false f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K false f) (MvPolynomial.C a)))
  rw [RingEquiv.apply_symm_apply, rawSameSideFstRing_mk K false f J]
  change ActualGraphCut.cutRead (wholeRawSameSideDense K false g J)
    (openRead (FirstUProduct K) J (MvPolynomial.C a)) = _
  change _ = wholeRawSameSideCutTransition K false f g J h
    (ActualGraphCut.cutRead (wholeRawSameSideDense K false f J) (openRead (FirstUProduct K) J (MvPolynomial.C a)))
  rw [wholeRawSameSideCutTransition_mk K false f g J h, partialSwitch_C]

theorem originalRawUUPair_reads_same_V (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    originalRawUUPairRightRead K f g J h (originalWholeRawU_V K g) =
      rawSameSideFstRing K false f J (originalWholeRawU_V K f) :=
  originalRawUUPair_reads_rawCoefficient K f g J h (firstFullWireRatio K)

theorem originalRawUUPair_reads_same_Pu (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    originalRawUUPairRightRead K f g J h (originalWholeRawU_Pu K g) =
      rawSameSideFstRing K false f J (originalWholeRawU_Pu K f) :=
  originalRawUUPair_reads_rawCoefficient K f g J h (firstURawWholePuCoeff K)

theorem originalRawUUPair_V_Pu_primeCover {A : Type v} [CommRing A] (f g : Fin 4 → Bool)
    (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J) (e : WholeRawSameSideCut K false f J →+* A)
    (p : PrimeSpectrum A) :
    p ∈ PrimeSpectrum.basicOpen (e (rawSameSideFstRing K false f J (originalWholeRawU_V K f))) ∨
      p ∈ PrimeSpectrum.basicOpen (e (originalRawUUPairRightRead K f g J h (originalWholeRawU_Pu K g))) := by
  rw [originalRawUUPair_reads_same_Pu]
  exact originalWholeRawU_V_Pu_primeCover K f (e.comp (rawSameSideFstRing K false f J)) p

#print axioms originalRawUUPair_reads_same_V
#print axioms originalRawUUPair_reads_same_Pu
#print axioms originalRawUUPair_V_Pu_primeCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
