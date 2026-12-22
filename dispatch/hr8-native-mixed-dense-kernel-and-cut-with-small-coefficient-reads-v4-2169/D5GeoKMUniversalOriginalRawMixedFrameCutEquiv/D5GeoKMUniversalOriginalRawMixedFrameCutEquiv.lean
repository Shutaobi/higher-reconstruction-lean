import D5GeoKMUniversalOriginalRawMixedFrameAmbientEquiv
import D5GeoKMUniversalOriginalRawMixedFrameDenseKernel

/-! The actual u-to-v affine kernel-cut transition on the mixed raw
ambient, where first reciprocity and the arbitrary residual frame switch
are simultaneously performed. The quotient transport is induced by the
literal ambient isomorphism and reads every original ambient element. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawMixedCutBaseAmbientRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance rawMixedCutLocalAmbientRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Localization.Away (denominator (FirstRawProjectiveReciprocal K) J)))

abbrev ActualRawMixedUFrameCut (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :=
  ActualRawMixedFrameAmbient K J ⧸ RingHom.ker (actualRawMixedUFrameDense K frame J)

abbrev ActualRawMixedVFrameCut (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :=
  ActualRawMixedFrameAmbient K J ⧸ RingHom.ker (actualRawMixedVFrameDense K frame J)

private theorem actualRawMixedAmbientEquiv_dense (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) :
    (actualRawMixedVFrameDense K g J).comp (actualRawMixedAmbientEquiv K J (originalVFrameDiff f g) hL).toRingHom =
      actualRawMixedUFrameDense K f J := by
  rw [actualRawMixedAmbientEquiv_toRingHom]
  exact actualRawMixedFirstResidual_same_dense_read K f g J hL

def actualRawMixedFrameCutEquiv (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) :
    ActualRawMixedUFrameCut K f J ≃+* ActualRawMixedVFrameCut K g J :=
  ActualGraphCut.transportAffineCut (R := ActualRawMixedFrameAmbient K J) (S := OldVDenseU K)
    (actualRawMixedUFrameDense K f J) (actualRawMixedVFrameDense K g J)
    (actualRawMixedAmbientEquiv K J (originalVFrameDiff f g) hL)
    (actualRawMixedAmbientEquiv_dense K f g J hL)

theorem actualRawMixedFrameCutEquiv_mk (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) (a : ActualRawMixedFrameAmbient K J) :
    actualRawMixedFrameCutEquiv K f g J hL
      (Ideal.Quotient.mk (RingHom.ker (actualRawMixedUFrameDense K f J)) a) =
      Ideal.Quotient.mk (RingHom.ker (actualRawMixedVFrameDense K g J))
        (actualRawMixedAmbientEquiv K J (originalVFrameDiff f g) hL a) :=
  ActualGraphCut.transportAffineCut_mk (R := ActualRawMixedFrameAmbient K J) (S := OldVDenseU K)
    (actualRawMixedUFrameDense K f J) (actualRawMixedVFrameDense K g J)
    (actualRawMixedAmbientEquiv K J (originalVFrameDiff f g) hL)
    (actualRawMixedAmbientEquiv_dense K f g J hL) a

#print axioms actualRawMixedFrameCutEquiv
#print axioms actualRawMixedFrameCutEquiv_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
