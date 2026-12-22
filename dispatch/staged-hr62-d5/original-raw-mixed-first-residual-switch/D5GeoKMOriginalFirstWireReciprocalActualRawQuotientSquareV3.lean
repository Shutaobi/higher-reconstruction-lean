import D5GeoKMOriginalFirstWireReciprocalActualRawQuotient
import D5GeoKMOriginalFirstWireReciprocalQuotientRawReads

/-! The independently defined original raw reciprocal graph switch and
the smaller first-wire graph switch are the same switch under the
proved U/V cut identifications. It commutes in both directions. -/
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

local instance reciprocalActualRawSquareRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalActualRawSquareURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalActualRawSquareVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)
local instance reciprocalActualRawSquareDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance reciprocalActualRawSquareUOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalUFrameDense K f))
local instance reciprocalActualRawSquareVOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalVFrameDense K f))
local instance reciprocalActualRawSquareUSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireUReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireUReciprocalGraphIdeal K f)
local instance reciprocalActualRawSquareVSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireVReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireVReciprocalGraphIdeal K f)


theorem originalFirstWireReciprocal_actual_raw_quotient_square (f : Fin 4 → Bool) :
    (originalFirstWireVActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).toRingHom =
      (originalFirstWireReciprocalGraphEquiv K f).toRingHom.comp (originalFirstWireUActualRawCutEquiv K f).toRingHom := by
  apply @reciprocalGraphQuotient_ext
    (FirstRawReciprocalFourAmbient K) (FirstWireVReciprocalGraphCut K f)
    (reciprocalActualRawSquareRawRing K) (reciprocalActualRawSquareVSmallerCutRing K f)
    (RingHom.ker (originalRawReciprocalUFrameDense K f))
    ((originalFirstWireVActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).toRingHom)
    ((originalFirstWireReciprocalGraphEquiv K f).toRingHom.comp (originalFirstWireUActualRawCutEquiv K f).toRingHom)
  intro a
  have hr := originalRawReciprocalFourFrame_cutEquiv_read K f a
  have hV := originalFirstWireVActualRawCutEquiv_mk K f (firstRawReciprocalFourEquiv K a)
  have hU := originalFirstWireUActualRawCutEquiv_mk K f a
  have hs := originalFirstWireReciprocalGraphEquiv_raw K f a
  exact ((congrArg (originalFirstWireVActualRawCutEquiv K f) hr).trans hV).trans
    (((congrArg (originalFirstWireReciprocalGraphEquiv K f) hU).trans hs).symm)

theorem originalFirstWireReciprocal_actual_raw_quotient_square_symm (f : Fin 4 → Bool) :
    (originalFirstWireUActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).symm.toRingHom =
      (originalFirstWireReciprocalGraphEquiv K f).symm.toRingHom.comp (originalFirstWireVActualRawCutEquiv K f).toRingHom :=
  @actualReciprocalSquare_reverse
    (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f))
    (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f))
    (FirstWireUReciprocalGraphCut K f) (FirstWireVReciprocalGraphCut K f)
    (reciprocalActualRawSquareUOriginalCutRing K f) (reciprocalActualRawSquareVOriginalCutRing K f)
    (reciprocalActualRawSquareUSmallerCutRing K f) (reciprocalActualRawSquareVSmallerCutRing K f)
    (originalRawReciprocalFourFrame_cutEquiv K f) (originalFirstWireReciprocalGraphEquiv K f)
    (originalFirstWireUActualRawCutEquiv K f) (originalFirstWireVActualRawCutEquiv K f)
    (originalFirstWireReciprocal_actual_raw_quotient_square K f)

#print axioms originalFirstWireReciprocal_actual_raw_quotient_square
#print axioms originalFirstWireReciprocal_actual_raw_quotient_square_symm

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
