import D5GeoKMOriginalPuFirstWireProductGraphProjectionCore

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalPuGraphProjectionProduct : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

private theorem originalPuGraphProjection_recover_read {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    (e : P ≃+* Q) (q : R →+* Q) (a : R) :
    e ((e.symm.toRingHom.comp q) a) = q a :=
  e.apply_symm_apply _

theorem originalPuFirstWireProductGraphProjection_scalar (flip : Fin 4 → Bool) :
    ((firstURawWholeFrameCutPuEquiv K flip).toRingHom.comp (originalPuFirstWireProductGraphProjection K flip)).comp
      (MvPolynomial.C : OldUPrincipal K →+* MvPolynomial (Fin 4) (OldUPrincipal K)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) := by
  apply RingHom.ext
  intro a
  exact (originalPuGraphProjection_recover_read
    (firstURawWholeFrameCutPuEquiv K flip) (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
    (MvPolynomial.C a)).trans (ReciprocalFrame.localizedRead_C (universalSixthGraphRatio K) flip a)

#print axioms originalPuFirstWireProductGraphProjection_scalar

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
