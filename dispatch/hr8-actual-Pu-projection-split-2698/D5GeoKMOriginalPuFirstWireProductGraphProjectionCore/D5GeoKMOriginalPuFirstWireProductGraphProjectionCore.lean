import D5GeoKMUniversalOriginalRawUFramePuRestriction

/-! Present the actual Pu-localized raw graph cut as the image of the
smaller OldUPrincipal polynomial ring. This core verifies surjectivity
independently of any comparison with ambient kernels or scalar maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalPuGraphProjectionProduct : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

private theorem originalPuGraphProjectionAbstract_surjective {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    (e : P ≃+* Q) (q : R →+* Q) (hq : Function.Surjective q) :
    Function.Surjective (e.symm.toRingHom.comp q) :=
  e.symm.surjective.comp hq

def originalPuFirstWireProductGraphProjection (flip : Fin 4 → Bool) :
    MvPolynomial (Fin 4) (OldUPrincipal K) →+* FirstURawWholeFrameCutPu K flip :=
  (firstURawWholeFrameCutPuEquiv K flip).symm.toRingHom.comp
    (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)

theorem originalPuFirstWireProductGraphProjection_surjective (flip : Fin 4 → Bool) :
    Function.Surjective (originalPuFirstWireProductGraphProjection K flip) :=
  originalPuGraphProjectionAbstract_surjective (firstURawWholeFrameCutPuEquiv K flip)
    (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
    (ReciprocalFrame.localizedRead_surjective (universalSixthGraphRatio K) flip)

#print axioms originalPuFirstWireProductGraphProjection_surjective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
