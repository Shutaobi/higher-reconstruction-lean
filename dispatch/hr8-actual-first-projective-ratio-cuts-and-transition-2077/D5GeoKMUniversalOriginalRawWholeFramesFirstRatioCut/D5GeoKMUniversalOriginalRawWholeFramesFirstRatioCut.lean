import D5GeoKMUniversalOriginalRawReciprocalFourFrameKernel

/-! Form the actual overlap of the two *whole* raw first-projective
affine frames by localizing at the original first ratio, leaving all
four residual affine slots untouched. The dense reads and their kernel
cuts are restrictions of the already defined whole raw original
evaluations, with the before-wire commutative square on every
ambient polynomial. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

local instance rawOriginalWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawOriginalRatioAmbientRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

def originalRawWholeFirstRatio : FirstOriginalReciprocalRawFour K := MvPolynomial.C (firstFullWireRatio K)

abbrev OriginalRawWholeFirstRatioOpen := Localization.Away (originalRawWholeFirstRatio K)

def originalRawWholeFirstRatioRead : FirstOriginalReciprocalRawFour K →+* OriginalRawWholeFirstRatioOpen K :=
  algebraMap _ _

def originalRawWholeFirstRatioPresentation : OriginalRawWholeFirstRatioOpen K ≃+* FirstRawReciprocalFourAmbient K :=
  RawAmbientCoeffAway.equiv (S := FirstRawProjectiveReciprocal K) (Fin 4) (firstFullWireRatio K)

theorem originalRawWholeFirstRatioPresentation_read (a : FirstOriginalReciprocalRawFour K) :
    originalRawWholeFirstRatioPresentation K (originalRawWholeFirstRatioRead K a) =
      MvPolynomial.map (firstRawProjectiveRead K) a :=
  RawAmbientCoeffAway.equiv_read (S := FirstRawProjectiveReciprocal K) (Fin 4) (firstFullWireRatio K) a

private theorem originalRawWholeFirstRatio_factor
    (f : FirstOriginalReciprocalRawFour K →+* OldVDenseU K)
    (g : FirstRawReciprocalFourAmbient K →+* OldVDenseU K)
    (h : g.comp (MvPolynomial.map (firstRawProjectiveRead K)) = f) :
    (g.comp (originalRawWholeFirstRatioPresentation K).toRingHom).comp (originalRawWholeFirstRatioRead K) = f := by
  apply RingHom.ext
  intro a
  change g (originalRawWholeFirstRatioPresentation K (originalRawWholeFirstRatioRead K a)) = f a
  rw [originalRawWholeFirstRatioPresentation_read]
  exact DFunLike.congr_fun h a

variable [CharZero K]

def originalRawUWholeFirstRatioDense (frame : Fin 4 → Bool) : OriginalRawWholeFirstRatioOpen K →+* OldVDenseU K :=
  (originalRawReciprocalUFrameDense K frame).comp (originalRawWholeFirstRatioPresentation K).toRingHom

def originalRawVWholeFirstRatioDense (frame : Fin 4 → Bool) : OriginalRawWholeFirstRatioOpen K →+* OldVDenseU K :=
  (originalRawReciprocalVFrameDense K frame).comp (originalRawWholeFirstRatioPresentation K).toRingHom

theorem originalRawUWholeFirstRatioDense_factor (frame : Fin 4 → Bool) :
    (originalRawUWholeFirstRatioDense K frame).comp (originalRawWholeFirstRatioRead K) =
      firstOriginalUFrameCommon_read K frame :=
  originalRawWholeFirstRatio_factor K (firstOriginalUFrameCommon_read K frame)
    (originalRawReciprocalUFrameDense K frame) (originalRawReciprocalUFrameDense_original K frame)

omit [CharZero K] in
theorem originalRawVWholeFirstRatioDense_factor (frame : Fin 4 → Bool) :
    (originalRawVWholeFirstRatioDense K frame).comp (originalRawWholeFirstRatioRead K) =
      firstOriginalVFrameCommon_read K frame :=
  originalRawWholeFirstRatio_factor K (firstOriginalVFrameCommon_read K frame)
    (originalRawReciprocalVFrameDense K frame) (originalRawReciprocalVFrameDense_original K frame)

abbrev OriginalRawUWholeFirstRatioCut (frame : Fin 4 → Bool) :=
  OriginalRawWholeFirstRatioOpen K ⧸ RingHom.ker (originalRawUWholeFirstRatioDense K frame)

abbrev OriginalRawVWholeFirstRatioCut (frame : Fin 4 → Bool) :=
  OriginalRawWholeFirstRatioOpen K ⧸ RingHom.ker (originalRawVWholeFirstRatioDense K frame)

def originalRawUWholeFirstRatioCutEquiv (frame : Fin 4 → Bool) :
    OriginalRawUWholeFirstRatioCut K frame ≃+*
      ActualGraphCut.CutAway (firstOriginalUFrameCommon_read K frame) (originalRawWholeFirstRatio K) :=
  ActualGraphCut.localAffineCutEquiv (firstOriginalUFrameCommon_read K frame) (originalRawWholeFirstRatio K)
    (originalRawUWholeFirstRatioDense K frame) (originalRawUWholeFirstRatioDense_factor K frame)

def originalRawVWholeFirstRatioCutEquiv (frame : Fin 4 → Bool) :
    OriginalRawVWholeFirstRatioCut K frame ≃+*
      ActualGraphCut.CutAway (firstOriginalVFrameCommon_read K frame) (originalRawWholeFirstRatio K) :=
  ActualGraphCut.localAffineCutEquiv (firstOriginalVFrameCommon_read K frame) (originalRawWholeFirstRatio K)
    (originalRawVWholeFirstRatioDense K frame) (originalRawVWholeFirstRatioDense_factor K frame)

theorem originalRawUWholeFirstRatioCutEquiv_mk (frame : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalRawUWholeFirstRatioCutEquiv K frame
      (Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K frame)) (originalRawWholeFirstRatioRead K a)) =
      algebraMap (ActualGraphCut.Cut (firstOriginalUFrameCommon_read K frame))
        (ActualGraphCut.CutAway (firstOriginalUFrameCommon_read K frame) (originalRawWholeFirstRatio K))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K frame) a) :=
  ActualGraphCut.localAffineCutEquiv_original (firstOriginalUFrameCommon_read K frame) (originalRawWholeFirstRatio K)
    (originalRawUWholeFirstRatioDense K frame) (originalRawUWholeFirstRatioDense_factor K frame) a

omit [CharZero K] in
theorem originalRawVWholeFirstRatioCutEquiv_mk (frame : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalRawVWholeFirstRatioCutEquiv K frame
      (Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K frame)) (originalRawWholeFirstRatioRead K a)) =
      algebraMap (ActualGraphCut.Cut (firstOriginalVFrameCommon_read K frame))
        (ActualGraphCut.CutAway (firstOriginalVFrameCommon_read K frame) (originalRawWholeFirstRatio K))
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K frame) a) :=
  ActualGraphCut.localAffineCutEquiv_original (firstOriginalVFrameCommon_read K frame) (originalRawWholeFirstRatio K)
    (originalRawVWholeFirstRatioDense K frame) (originalRawVWholeFirstRatioDense_factor K frame) a

#print axioms originalRawWholeFirstRatioPresentation_read
#print axioms originalRawUWholeFirstRatioDense_factor
#print axioms originalRawVWholeFirstRatioDense_factor
#print axioms originalRawUWholeFirstRatioCutEquiv_mk
#print axioms originalRawVWholeFirstRatioCutEquiv_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
