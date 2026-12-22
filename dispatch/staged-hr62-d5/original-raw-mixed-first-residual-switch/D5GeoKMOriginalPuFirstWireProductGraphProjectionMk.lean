import D5GeoKMOriginalPuFirstWireProductGraphProjectionCore

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalPuGraphProjectionProduct : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

private theorem originalPuGraphProjection_read_of_eq {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    (e : P ≃+* Q) (q : R →+* Q) (a : R) (b : P) (h : e b = q a) :
    (e.symm.toRingHom.comp q) a = b :=
  (congrArg e.symm h.symm).trans (e.symm_apply_apply b)

theorem originalPuFirstWireProductGraphProjection_mk (flip : Fin 4 → Bool)
    (a : FirstURawWholeResidualAmbient K) :
    originalPuFirstWireProductGraphProjection K flip (firstURawOnPuAmbientMap K (firstURawWholePuMap K a)) =
      firstURawWholeFrameCutPuRead K flip a :=
  originalPuGraphProjection_read_of_eq
    (firstURawWholeFrameCutPuEquiv K flip)
    (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
    (firstURawOnPuAmbientMap K (firstURawWholePuMap K a)) (firstURawWholeFrameCutPuRead K flip a)
    (firstURawWholeFrameCutPuEquiv_ambient K flip a)

#print axioms originalPuFirstWireProductGraphProjection_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
