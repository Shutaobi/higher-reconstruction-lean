import D5GeoKMUniversalOriginalRawMixedFrameDenseReads

/-! The actual mixed common graph cut is a principal open of the same
original first-ratio graph cut.  The second denominator is exactly the
product of the named residual coordinates.  These two identifications
keep the original dense map (OldVDenseU), and do not change the
graph ideal after Cartan specialization or completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance actualRawMixedPrincipalOriginalRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

abbrev actualRawMixedResidualDen (J : Finset (Fin 4)) : FirstRawReciprocalFourAmbient K :=
  denominator (FirstRawProjectiveReciprocal K) J

private theorem actualRawMixedUFrameDense_factors (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedUFrameDense K f J).comp
      (algebraMap (FirstRawReciprocalFourAmbient K) (ActualRawMixedFrameAmbient K J)) =
    originalRawReciprocalUFrameDense K f :=
  RingHom.ext (actualRawMixedUFrameDense_original K f J)

private theorem actualRawMixedVFrameDense_factors (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedVFrameDense K f J).comp
      (algebraMap (FirstRawReciprocalFourAmbient K) (ActualRawMixedFrameAmbient K J)) =
    originalRawReciprocalVFrameDense K f :=
  RingHom.ext (actualRawMixedVFrameDense_original K f J)

def actualRawMixedUFrameOwnPrincipalEquiv (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualGraphCut.Cut (actualRawMixedUFrameDense K f J) ≃+*
      ActualGraphCut.CutAway (originalRawReciprocalUFrameDense K f) (actualRawMixedResidualDen K J) :=
  ActualGraphCut.localAffineCutEquiv (originalRawReciprocalUFrameDense K f)
    (actualRawMixedResidualDen K J) (actualRawMixedUFrameDense K f J)
    (actualRawMixedUFrameDense_factors K f J)

def actualRawMixedVFrameOwnPrincipalEquiv (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualGraphCut.Cut (actualRawMixedVFrameDense K f J) ≃+*
      ActualGraphCut.CutAway (originalRawReciprocalVFrameDense K f) (actualRawMixedResidualDen K J) :=
  ActualGraphCut.localAffineCutEquiv (originalRawReciprocalVFrameDense K f)
    (actualRawMixedResidualDen K J) (actualRawMixedVFrameDense K f J)
    (actualRawMixedVFrameDense_factors K f J)

theorem actualRawMixedUFrameOwnPrincipalEquiv_mk (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstRawReciprocalFourAmbient K) :
    actualRawMixedUFrameOwnPrincipalEquiv K f J
      (ActualGraphCut.cutRead (actualRawMixedUFrameDense K f J) (openRead (FirstRawProjectiveReciprocal K) J a)) =
      algebraMap (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f))
        (ActualGraphCut.CutAway (originalRawReciprocalUFrameDense K f) (actualRawMixedResidualDen K J))
        (ActualGraphCut.cutRead (originalRawReciprocalUFrameDense K f) a) :=
  ActualGraphCut.localAffineCutEquiv_original (originalRawReciprocalUFrameDense K f)
    (actualRawMixedResidualDen K J) (actualRawMixedUFrameDense K f J)
    (actualRawMixedUFrameDense_factors K f J) a

theorem actualRawMixedVFrameOwnPrincipalEquiv_mk (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstRawReciprocalFourAmbient K) :
    actualRawMixedVFrameOwnPrincipalEquiv K f J
      (ActualGraphCut.cutRead (actualRawMixedVFrameDense K f J) (openRead (FirstRawProjectiveReciprocal K) J a)) =
      algebraMap (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f))
        (ActualGraphCut.CutAway (originalRawReciprocalVFrameDense K f) (actualRawMixedResidualDen K J))
        (ActualGraphCut.cutRead (originalRawReciprocalVFrameDense K f) a) :=
  ActualGraphCut.localAffineCutEquiv_original (originalRawReciprocalVFrameDense K f)
    (actualRawMixedResidualDen K J) (actualRawMixedVFrameDense K f J)
    (actualRawMixedVFrameDense_factors K f J) a

#print axioms actualRawMixedUFrameOwnPrincipalEquiv_mk
#print axioms actualRawMixedVFrameOwnPrincipalEquiv_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
