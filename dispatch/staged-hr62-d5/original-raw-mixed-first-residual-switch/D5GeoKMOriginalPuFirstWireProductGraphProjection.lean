import D5GeoKMOriginalPuFirstWireProductClosureIdeal
import D5GeoKMUniversalOriginalRawUFramePuRestriction

/-! The smaller actual Pu first-wire product maps onto the *original*
raw graph quotient localized at Pu. The map is proved on the original
ambient reads, not on a newly defined copy of the closure. Its scalar
is the existing old Pu-ring inclusion into the named alternate chart.
There is no inversion of the first ratio V in the source. -/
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

private theorem originalPuGraphProjection_recover_read {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    (e : P ≃+* Q) (q : R →+* Q) (a : R) :
    e ((e.symm.toRingHom.comp q) a) = q a :=
  e.apply_symm_apply _

def originalPuFirstWireProductGraphProjection (flip : Fin 4 → Bool) :
    MvPolynomial (Fin 4) (OldUPrincipal K) →+* FirstURawWholeFrameCutPu K flip :=
  (firstURawWholeFrameCutPuEquiv K flip).symm.toRingHom.comp
    (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)

theorem originalPuFirstWireProductGraphProjection_surjective (flip : Fin 4 → Bool) :
    Function.Surjective (originalPuFirstWireProductGraphProjection K flip) :=
  (firstURawWholeFrameCutPuEquiv K flip).symm.surjective.comp
    (ReciprocalFrame.localizedRead_surjective (universalSixthGraphRatio K) flip)

theorem originalPuFirstWireProductGraphProjection_kernel (flip : Fin 4 → Bool) :
    RingHom.ker (originalPuFirstWireProductGraphProjection K flip) =
      RingHom.ker (sixthActualAlternateDenseRead K flip) := by
  calc
    _ = RingHom.ker (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip) :=
      RingHom.ker_comp_of_injective _ (firstURawWholeFrameCutPuEquiv K flip).symm.injective
    _ = _ := by
      rw [sixthActualAlternate_same_dense_read]
      exact (ReciprocalFrame.denseRead_kernel (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
        (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K)).symm

theorem originalPuFirstWireProductGraphProjection_mk (flip : Fin 4 → Bool)
    (a : FirstURawWholeResidualAmbient K) :
    originalPuFirstWireProductGraphProjection K flip (firstURawOnPuAmbientMap K (firstURawWholePuMap K a)) =
      firstURawWholeFrameCutPuRead K flip a :=
  originalPuGraphProjection_read_of_eq
    (firstURawWholeFrameCutPuEquiv K flip)
    (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
    (firstURawOnPuAmbientMap K (firstURawWholePuMap K a)) (firstURawWholeFrameCutPuRead K flip a)
    (firstURawWholeFrameCutPuEquiv_ambient K flip a)

theorem originalPuFirstWireProductGraphProjection_scalar (flip : Fin 4 → Bool) :
    ((firstURawWholeFrameCutPuEquiv K flip).toRingHom.comp (originalPuFirstWireProductGraphProjection K flip)).comp
      (MvPolynomial.C : OldUPrincipal K →+* MvPolynomial (Fin 4) (OldUPrincipal K)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) := by
  apply RingHom.ext
  intro a
  exact (originalPuGraphProjection_recover_read
    (firstURawWholeFrameCutPuEquiv K flip) (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
    (MvPolynomial.C a)).trans (ReciprocalFrame.localizedRead_C (universalSixthGraphRatio K) flip a)

#print axioms originalPuFirstWireProductGraphProjection_surjective
#print axioms originalPuFirstWireProductGraphProjection_kernel
#print axioms originalPuFirstWireProductGraphProjection_mk
#print axioms originalPuFirstWireProductGraphProjection_scalar

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
