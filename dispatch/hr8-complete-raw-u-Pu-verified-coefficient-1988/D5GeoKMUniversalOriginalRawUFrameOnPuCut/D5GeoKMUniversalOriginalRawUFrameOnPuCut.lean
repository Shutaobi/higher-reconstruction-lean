import D5GeoKMUniversalSixthActualWholeAmbientCut
import D5GeoKMUniversalSixthActualAlternateFrameLocalization

/-! Work in the literal original first-u projective affine presentation
with P_u localized, before imposing the first wire kernel on its
coefficients. For each of the sixteen literal residual frames, its
actual raw ambient graph kernel cut is the previously constructed sixth
alternate localization. Retain the actual old coefficient and each
marked projective variable. V is not inverted in the resulting ring
unless forced by the chosen frame itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstURawOnPuAmbientRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

def firstURawOnPuAmbientMap : FirstUSixthWholeAmbient K →+* MvPolynomial (Fin 4) (OldUPrincipal K) :=
  MvPolynomial.map (firstUProductPuToSixth K)

omit [CharZero K] in
private theorem firstURawOnPuAmbientMap_surjective : Function.Surjective (firstURawOnPuAmbientMap K) :=
  MvPolynomial.map_surjective (firstUProductPuToSixth K) (firstUSixth_localized_wire_surjective K)

def firstURawOnPuDenseRead (flip : Fin 4 → Bool) : FirstUSixthWholeAmbient K →+* OldUPrincipalV K :=
  (sixthActualAlternateDenseRead K flip).comp (firstURawOnPuAmbientMap K)

def firstURawOnPuLocalizedRead (flip : Fin 4 → Bool) :
    FirstUSixthWholeAmbient K →+* SixthActualAlternateLocalization K flip :=
  (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip).comp (firstURawOnPuAmbientMap K)

private theorem firstURawOnPuLocalizedRead_surjective (flip : Fin 4 → Bool) :
    Function.Surjective (firstURawOnPuLocalizedRead K flip) :=
  (ReciprocalFrame.localizedRead_surjective (universalSixthGraphRatio K) flip).comp
    (firstURawOnPuAmbientMap_surjective K)

theorem firstURawOnPu_same_ambient_kernel (flip : Fin 4 → Bool) :
    RingHom.ker (firstURawOnPuDenseRead K flip) = RingHom.ker (firstURawOnPuLocalizedRead K flip) := by
  change RingHom.ker ((sixthActualAlternateDenseRead K flip).comp (firstURawOnPuAmbientMap K)) =
    RingHom.ker ((ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip).comp (firstURawOnPuAmbientMap K))
  rw [← RingHom.comap_ker (sixthActualAlternateDenseRead K flip) (firstURawOnPuAmbientMap K),
    ← RingHom.comap_ker (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip)
      (firstURawOnPuAmbientMap K), sixthActualAlternate_same_dense_read]
  rw [ReciprocalFrame.denseRead_kernel (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
    (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K)]

abbrev FirstURawOnPuFrameCut (flip : Fin 4 → Bool) :=
  FirstUSixthWholeAmbient K ⧸ RingHom.ker (firstURawOnPuDenseRead K flip)

def firstURawOnPuClosureEquiv (flip : Fin 4 → Bool) :
    FirstURawOnPuFrameCut K flip ≃+* SixthActualAlternateLocalization K flip :=
  (Ideal.quotEquivOfEq (firstURawOnPu_same_ambient_kernel K flip)).trans
    ((firstURawOnPuLocalizedRead K flip).quotientKerEquivOfSurjective (firstURawOnPuLocalizedRead_surjective K flip))

theorem firstURawOnPuClosure_ambient (flip : Fin 4 → Bool) (a : FirstUSixthWholeAmbient K) :
    firstURawOnPuClosureEquiv K flip (Ideal.Quotient.mk (RingHom.ker (firstURawOnPuDenseRead K flip)) a) =
      firstURawOnPuLocalizedRead K flip a := by
  rw [firstURawOnPuClosureEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem firstURawOnPuClosure_C (flip : Fin 4 → Bool) (a : firstUProductOriginalPu K) :
    firstURawOnPuClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (firstURawOnPuDenseRead K flip)) (MvPolynomial.C a)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) (firstUProductPuToSixth K a) := by
  rw [firstURawOnPuClosure_ambient]
  change ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip
    (MvPolynomial.map (firstUProductPuToSixth K) (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C, ReciprocalFrame.localizedRead_C]

theorem firstURawOnPuClosure_X (flip : Fin 4 → Bool) (j : Fin 4) :
    firstURawOnPuClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (firstURawOnPuDenseRead K flip)) (MvPolynomial.X j)) =
      ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip (MvPolynomial.X j) := by
  rw [firstURawOnPuClosure_ambient]
  change ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip
    (MvPolynomial.map (firstUProductPuToSixth K) (MvPolynomial.X j)) = _
  rw [MvPolynomial.map_X]

#print axioms firstURawOnPu_same_ambient_kernel
#print axioms firstURawOnPuClosureEquiv
#print axioms firstURawOnPuClosure_ambient
#print axioms firstURawOnPuClosure_C
#print axioms firstURawOnPuClosure_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
