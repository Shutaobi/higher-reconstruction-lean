import D5GeoKMOriginalFirstWireReciprocalActualRawQuotientSquareForward

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem actualReciprocalSquare_reverse {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (e : A ≃+* B) (q : C ≃+* D) (p : A ≃+* C) (r : B ≃+* D)
    (h : r.toRingHom.comp e.toRingHom = q.toRingHom.comp p.toRingHom) :
    p.toRingHom.comp e.symm.toRingHom = q.symm.toRingHom.comp r.toRingHom := by
  apply RingHom.ext
  intro b
  apply q.injective
  have hb : r (e (e.symm b)) = q (p (e.symm b)) := DFunLike.congr_fun h (e.symm b)
  exact (hb.symm.trans (congrArg r (e.apply_symm_apply b))).trans (q.apply_symm_apply (r b)).symm

open W4Universal UniversalResidual

variable (K : Type u) [Field K] [CharZero K]

local instance reciprocalActualRawBackwardRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalActualRawBackwardURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalActualRawBackwardVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)
local instance reciprocalActualRawBackwardDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance reciprocalActualRawBackwardUOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalUFrameDense K f))
local instance reciprocalActualRawBackwardVOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalVFrameDense K f))
local instance reciprocalActualRawBackwardUSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireUReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireUReciprocalGraphIdeal K f)
local instance reciprocalActualRawBackwardVSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireVReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireVReciprocalGraphIdeal K f)


theorem originalFirstWireReciprocal_actual_raw_quotient_square_symm (f : Fin 4 → Bool) :
    (originalFirstWireUActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).symm.toRingHom =
      (originalFirstWireReciprocalGraphEquiv K f).symm.toRingHom.comp (originalFirstWireVActualRawCutEquiv K f).toRingHom :=
  @actualReciprocalSquare_reverse
    (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f))
    (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f))
    (FirstWireUReciprocalGraphCut K f) (FirstWireVReciprocalGraphCut K f)
    (reciprocalActualRawBackwardUOriginalCutRing K f) (reciprocalActualRawBackwardVOriginalCutRing K f)
    (reciprocalActualRawBackwardUSmallerCutRing K f) (reciprocalActualRawBackwardVSmallerCutRing K f)
    (originalRawReciprocalFourFrame_cutEquiv K f) (originalFirstWireReciprocalGraphEquiv K f)
    (originalFirstWireUActualRawCutEquiv K f) (originalFirstWireVActualRawCutEquiv K f)
    (originalFirstWireReciprocal_actual_raw_quotient_square K f)

#print axioms originalFirstWireReciprocal_actual_raw_quotient_square_symm

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
