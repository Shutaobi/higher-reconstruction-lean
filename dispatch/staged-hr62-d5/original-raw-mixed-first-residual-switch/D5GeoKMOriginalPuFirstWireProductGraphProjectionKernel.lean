import D5GeoKMOriginalPuFirstWireProductGraphProjectionCore

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalPuGraphProjectionProduct : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

private theorem originalPuGraphProjectionAbstract_ker {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    (e : P ≃+* Q) (q : R →+* Q) : RingHom.ker (e.symm.toRingHom.comp q) = RingHom.ker q :=
  RingHom.ker_comp_of_injective q e.symm.injective

private theorem originalPuGraphProjectionOldDense_ker (flip : Fin 4 → Bool) :
    RingHom.ker (sixthActualAlternateDenseRead K flip) =
      RingHom.ker (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip) := by
  rw [sixthActualAlternate_same_dense_read]
  exact ReciprocalFrame.denseRead_kernel (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
    (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K)

theorem originalPuFirstWireProductGraphProjection_kernel (flip : Fin 4 → Bool) :
    RingHom.ker (originalPuFirstWireProductGraphProjection K flip) =
      RingHom.ker (sixthActualAlternateDenseRead K flip) := by
  calc
    _ = RingHom.ker (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip) :=
      originalPuGraphProjectionAbstract_ker (firstURawWholeFrameCutPuEquiv K flip)
        (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
    _ = _ := (originalPuGraphProjectionOldDense_ker K flip).symm

#print axioms originalPuFirstWireProductGraphProjection_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
