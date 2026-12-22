import D5GeoKMUniversalFirstFullWireOverlapEquiv

/-! The four residual affine coordinates over the exact reciprocal
first wire. The reciprocal is the original U-to-V coefficient
equivalence, with its literal inverse, not a new scalar isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalFour_roundtrip {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (MvPolynomial.map e.symm.toRingHom).comp (MvPolynomial.map e.toRingHom) =
      RingHom.id (MvPolynomial (Fin 4) R) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map e.symm.toRingHom (MvPolynomial.map e.toRingHom (MvPolynomial.C a)) = MvPolynomial.C a
    simp only [MvPolynomial.map_C]
    exact congrArg (MvPolynomial.C : R →+* MvPolynomial (Fin 4) R) (e.symm_apply_apply a)
  · intro j
    change MvPolynomial.map e.symm.toRingHom (MvPolynomial.map e.toRingHom (MvPolynomial.X j)) = MvPolynomial.X j
    simp only [MvPolynomial.map_X]

private def reciprocalFourPolynomialEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    MvPolynomial (Fin 4) R ≃+* MvPolynomial (Fin 4) S :=
  RingEquiv.ofRingHom (MvPolynomial.map e.toRingHom) (MvPolynomial.map e.symm.toRingHom)
    (by simpa only [RingEquiv.symm_symm] using reciprocalFour_roundtrip e.symm) (reciprocalFour_roundtrip e)

variable (K : Type u) [Field K]

def originalFirstWireReciprocalPolynomialEquiv :
    MvPolynomial (Fin 4) (FullFirstUReciprocal K) ≃+* MvPolynomial (Fin 4) (FullFirstVReciprocal K) :=
  reciprocalFourPolynomialEquiv (actualFirstFullWireOverlapEquiv K)

theorem originalFirstWireReciprocalPolynomialEquiv_hom :
    (originalFirstWireReciprocalPolynomialEquiv K).toRingHom =
      MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom := by
  apply RingHom.ext
  intro x
  rfl

theorem originalFirstWireReciprocalPolynomialEquiv_inv_hom :
    (originalFirstWireReciprocalPolynomialEquiv K).symm.toRingHom =
      MvPolynomial.map (actualFirstFullWireOverlapEquiv K).symm.toRingHom := by
  apply RingHom.ext
  intro x
  rfl

#print axioms originalFirstWireReciprocalPolynomialEquiv_hom
#print axioms originalFirstWireReciprocalPolynomialEquiv_inv_hom

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
