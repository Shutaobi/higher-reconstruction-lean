import D5GeoKMOriginalFirstWireReciprocalActualRawQuotientSquareOnMk

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalGraphQuotient_ext {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) {F G : R ⧸ I →+* S}
    (h : ∀ a, F (Ideal.Quotient.mk I a) = G (Ideal.Quotient.mk I a)) : F = G := by
  apply RingHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact h a

open W4Universal UniversalResidual

variable (K : Type u) [Field K] [CharZero K]

local instance reciprocalActualRawForwardRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalActualRawForwardURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalActualRawForwardVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)
local instance reciprocalActualRawForwardDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance reciprocalActualRawForwardUOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalUFrameDense K f))
local instance reciprocalActualRawForwardVOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalVFrameDense K f))
local instance reciprocalActualRawForwardUSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireUReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireUReciprocalGraphIdeal K f)
local instance reciprocalActualRawForwardVSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireVReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireVReciprocalGraphIdeal K f)


theorem originalFirstWireReciprocal_actual_raw_quotient_square (f : Fin 4 → Bool) :
    (originalFirstWireVActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).toRingHom =
      (originalFirstWireReciprocalGraphEquiv K f).toRingHom.comp (originalFirstWireUActualRawCutEquiv K f).toRingHom :=
  @reciprocalGraphQuotient_ext
    (FirstRawReciprocalFourAmbient K) (FirstWireVReciprocalGraphCut K f)
    (reciprocalActualRawForwardRawRing K) (reciprocalActualRawForwardVSmallerCutRing K f)
    (RingHom.ker (originalRawReciprocalUFrameDense K f))
    (originalFirstWireActualRawSquareLeft K f) (originalFirstWireActualRawSquareRight K f)
    (originalFirstWireReciprocal_actual_raw_quotient_square_on_mk K f)

#print axioms originalFirstWireReciprocal_actual_raw_quotient_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
