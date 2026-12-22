import D5GeoKMUniversalSixthActualAlternateFrameLocalization

/-! The actual sixth alternate kernel cut's map to the same old reciprocal
V-open. This arrow is derived from the existing actual quotient evaluation,
so its read of every ambient polynomial is fixed before any gluing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

def sixthActualAlternateToCommon (flip : Fin 4 → Bool) :
    SixthActualAlternateLocalization K flip →+* OldUPrincipalV K :=
  (sixthActualAlternateDenseRead K flip).kerLift.comp (sixthActualAlternateClosureEquiv K flip).symm.toRingHom

theorem sixthActualAlternateToCommon_ambient (flip : Fin 4 → Bool)
    (a : MvPolynomial (Fin 4) (OldUPrincipal K)) :
    sixthActualAlternateToCommon K flip (sixthActualAlternateClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) a)) =
      sixthActualAlternateDenseRead K flip a := by
  change (sixthActualAlternateDenseRead K flip).kerLift ((sixthActualAlternateClosureEquiv K flip).symm
    (sixthActualAlternateClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) a))) =
      sixthActualAlternateDenseRead K flip a
  rw [RingEquiv.symm_apply_apply, RingHom.kerLift_mk]

theorem sixthActualAlternateToCommon_base (flip : Fin 4 → Bool) (a : OldUPrincipal K) :
    sixthActualAlternateToCommon K flip
      (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a) =
        oldUPrincipalVRead K a := by
  rw [← sixthActualAlternateClosureEquiv_scalar K flip a, sixthActualAlternateToCommon_ambient]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem sixthActualAlternateToCommon_X (flip : Fin 4 → Bool) (j : Fin 4) :
    sixthActualAlternateToCommon K flip (sixthActualAlternateClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) (MvPolynomial.X j))) =
      sixthActualAlternateDenseVar K flip j := by
  rw [sixthActualAlternateToCommon_ambient]
  exact MvPolynomial.eval₂Hom_X' _ _ _

#print axioms sixthActualAlternateToCommon
#print axioms sixthActualAlternateToCommon_ambient
#print axioms sixthActualAlternateToCommon_base
#print axioms sixthActualAlternateToCommon_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
