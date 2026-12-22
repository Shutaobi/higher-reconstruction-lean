import D5GeoKMOriginalFirstWireReciprocalActualRawQuotient
import D5GeoKMOriginalFirstWireReciprocalQuotientRawReads

/-! Four separately typed actual quotient elements, and the square on them. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalGraphSquareJoin_mk {R S C D : Type u}
    [CommRing R] [CommRing S] [CommRing C] [CommRing D]
    (e : R ≃+* S) (p : R ≃+* C) (r : S ≃+* D) (q : C ≃+* D)
    (x : R) (y : S) (z : C) (w : D)
    (he : e x = y) (hp : p x = z) (hr : r y = w) (hq : q z = w) :
    (r.toRingHom.comp e.toRingHom) x = (q.toRingHom.comp p.toRingHom) x :=
  ((congrArg r he).trans hr).trans (((congrArg q hp).trans hq).symm)

open W4Universal UniversalResidual

variable (K : Type u) [Field K] [CharZero K]

local instance reciprocalActualRawPointRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalActualRawPointURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalActualRawPointVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)
local instance reciprocalActualRawPointDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance reciprocalActualRawPointUOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalUFrameDense K f))
local instance reciprocalActualRawPointVOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalVFrameDense K f))
local instance reciprocalActualRawPointUSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireUReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireUReciprocalGraphIdeal K f)
local instance reciprocalActualRawPointVSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireVReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireVReciprocalGraphIdeal K f)


def originalFirstWireActualRawSquareLeft (f : Fin 4 → Bool) :
    ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f) →+* FirstWireVReciprocalGraphCut K f :=
  (originalFirstWireVActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).toRingHom

def originalFirstWireActualRawSquareRight (f : Fin 4 → Bool) :
    ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f) →+* FirstWireVReciprocalGraphCut K f :=
  (originalFirstWireReciprocalGraphEquiv K f).toRingHom.comp (originalFirstWireUActualRawCutEquiv K f).toRingHom

theorem originalFirstWireReciprocal_actual_raw_quotient_square_on_mk
    (f : Fin 4 → Bool) (a : FirstRawReciprocalFourAmbient K) :
    originalFirstWireActualRawSquareLeft K f (ActualGraphCut.cutRead (originalRawReciprocalUFrameDense K f) a) =
      originalFirstWireActualRawSquareRight K f (ActualGraphCut.cutRead (originalRawReciprocalUFrameDense K f) a) := by
  let x : ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f) :=
    ActualGraphCut.cutRead (originalRawReciprocalUFrameDense K f) a
  let y : ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f) :=
    ActualGraphCut.cutRead (originalRawReciprocalVFrameDense K f) (firstRawReciprocalFourEquiv K a)
  let z : FirstWireUReciprocalGraphCut K f := originalFirstWireReciprocalUFromRaw K f a
  let w : FirstWireVReciprocalGraphCut K f := originalFirstWireReciprocalVFromRaw K f (firstRawReciprocalFourEquiv K a)
  have he : originalRawReciprocalFourFrame_cutEquiv K f x = y :=
    originalRawReciprocalFourFrame_cutEquiv_read K f a
  have hp : originalFirstWireUActualRawCutEquiv K f x = z := originalFirstWireUActualRawCutEquiv_mk K f a
  have hr : originalFirstWireVActualRawCutEquiv K f y = w :=
    originalFirstWireVActualRawCutEquiv_mk K f (firstRawReciprocalFourEquiv K a)
  have hq : originalFirstWireReciprocalGraphEquiv K f z = w := originalFirstWireReciprocalGraphEquiv_raw K f a
  exact @reciprocalGraphSquareJoin_mk
    (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f))
    (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f))
    (FirstWireUReciprocalGraphCut K f) (FirstWireVReciprocalGraphCut K f)
    (reciprocalActualRawPointUOriginalCutRing K f) (reciprocalActualRawPointVOriginalCutRing K f)
    (reciprocalActualRawPointUSmallerCutRing K f) (reciprocalActualRawPointVSmallerCutRing K f)
    (originalRawReciprocalFourFrame_cutEquiv K f) (originalFirstWireUActualRawCutEquiv K f)
    (originalFirstWireVActualRawCutEquiv K f) (originalFirstWireReciprocalGraphEquiv K f)
    x y z w he hp hr hq

#print axioms originalFirstWireReciprocal_actual_raw_quotient_square_on_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
