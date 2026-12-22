import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioCut

/-! Transport the actual whole raw u/v graph cuts on their principal
first-projective reciprocal overlap. The switch on the localized
original ambient is the conjugate of the accepted original raw
projective switch, with all four residual coordinates fixed. It carries
the exact same original dense reads and same kernel ideals. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

local instance originalRatioTransitionWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalRatioTransitionOpenRing : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))

def originalRawWholeFirstRatioFlip :
    OriginalRawWholeFirstRatioOpen K ≃+* OriginalRawWholeFirstRatioOpen K :=
  ((originalRawWholeFirstRatioPresentation K).trans (firstRawReciprocalFourEquiv K)).trans
    (originalRawWholeFirstRatioPresentation K).symm

theorem originalRawWholeFirstRatioFlip_presentation (a : OriginalRawWholeFirstRatioOpen K) :
    originalRawWholeFirstRatioPresentation K (originalRawWholeFirstRatioFlip K a) =
      firstRawReciprocalFourEquiv K (originalRawWholeFirstRatioPresentation K a) := by
  let e := originalRawWholeFirstRatioPresentation K
  change e (e.symm (firstRawReciprocalFourEquiv K (e a))) = _
  exact e.apply_symm_apply _

variable [CharZero K]

theorem originalRawWholeFirstRatioFlip_same_read (frame : Fin 4 → Bool) :
    (originalRawVWholeFirstRatioDense K frame).comp (originalRawWholeFirstRatioFlip K).toRingHom =
      originalRawUWholeFirstRatioDense K frame := by
  apply RingHom.ext
  intro a
  change originalRawReciprocalVFrameDense K frame (originalRawWholeFirstRatioPresentation K
    (originalRawWholeFirstRatioFlip K a)) =
      originalRawReciprocalUFrameDense K frame (originalRawWholeFirstRatioPresentation K a)
  rw [originalRawWholeFirstRatioFlip_presentation]
  exact DFunLike.congr_fun (originalRawReciprocalFourFrame_same_read K frame)
    (originalRawWholeFirstRatioPresentation K a)

theorem originalRawWholeFirstRatioFlip_same_kernel (frame : Fin 4 → Bool) :
    Ideal.comap (originalRawWholeFirstRatioFlip K).toRingHom (RingHom.ker (originalRawVWholeFirstRatioDense K frame)) =
      RingHom.ker (originalRawUWholeFirstRatioDense K frame) := by
  rw [RingHom.comap_ker, originalRawWholeFirstRatioFlip_same_read]

def originalRawWholeFirstRatioTransition (frame : Fin 4 → Bool) :
    OriginalRawUWholeFirstRatioCut K frame ≃+* OriginalRawVWholeFirstRatioCut K frame :=
  ActualGraphCut.transportAffineCut (R := OriginalRawWholeFirstRatioOpen K) (S := OldVDenseU K)
    (originalRawUWholeFirstRatioDense K frame)
    (originalRawVWholeFirstRatioDense K frame) (originalRawWholeFirstRatioFlip K)
    (originalRawWholeFirstRatioFlip_same_read K frame)

theorem originalRawWholeFirstRatioTransition_mk (frame : Fin 4 → Bool) (a : OriginalRawWholeFirstRatioOpen K) :
    originalRawWholeFirstRatioTransition K frame
      (Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K frame)) a) =
        Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K frame))
          (originalRawWholeFirstRatioFlip K a) :=
  ActualGraphCut.transportAffineCut_mk (R := OriginalRawWholeFirstRatioOpen K) (S := OldVDenseU K)
    (originalRawUWholeFirstRatioDense K frame)
    (originalRawVWholeFirstRatioDense K frame) (originalRawWholeFirstRatioFlip K)
    (originalRawWholeFirstRatioFlip_same_read K frame) a

#print axioms originalRawWholeFirstRatioFlip_presentation
#print axioms originalRawWholeFirstRatioFlip_same_read
#print axioms originalRawWholeFirstRatioFlip_same_kernel
#print axioms originalRawWholeFirstRatioTransition_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
