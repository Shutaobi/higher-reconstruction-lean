import D5GeoKMAffineGraphReciprocalFrame
import D5GeoKMUniversalSixthActualAlternateFrameClosure

/-! Identify the kernel cut in each of the sixteen literal alternate
projective frames with the correct principal localization of the
original sixth chart over D(P_u). The dense V-open is used only to
compare the same affine graph kernel. V is not inverted in the
resulting chart unless already forced by its flipped coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def sixthActualAlternateDenominator (flip : Fin 4 → Bool) : OldUPrincipal K :=
  ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) flip

abbrev SixthActualAlternateLocalization (flip : Fin 4 → Bool) :=
  ReciprocalFrame.FlipLocalization (universalSixthGraphRatio K) flip

theorem sixthActualAlternate_same_dense_read (flip : Fin 4 → Bool) :
    sixthActualAlternateDenseRead K flip =
      ReciprocalFrame.denseRead (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
        (sixthActualDense_ratio_isUnit K) := rfl

def sixthActualAlternateClosureEquiv (flip : Fin 4 → Bool) :
    SixthActualAlternateClosure K flip ≃+* SixthActualAlternateLocalization K flip :=
  ReciprocalFrame.closureRingEquiv (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
    (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K)

theorem sixthActualAlternateClosureEquiv_scalar (flip : Fin 4 → Bool) (a : OldUPrincipal K) :
    sixthActualAlternateClosureEquiv K flip
        (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) (MvPolynomial.C a)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a :=
  ReciprocalFrame.closureRingEquiv_C (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
    (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K) a

theorem sixthActualAlternateClosureEquiv_X_keep (flip : Fin 4 → Bool) (j : Fin 4) (h : flip j ≠ true) :
    sixthActualAlternateClosureEquiv K flip
        (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) (MvPolynomial.X j)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) (universalSixthGraphRatio K j) := by
  change ReciprocalFrame.closureRingEquiv (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
      (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K) (Ideal.Quotient.mk _ _) = _
  rw [ReciprocalFrame.closureRingEquiv_mk]
  exact ReciprocalFrame.localizedRead_X_unflipped (universalSixthGraphRatio K) flip j h

theorem sixthActualAlternateClosureEquiv_X_flip (flip : Fin 4 → Bool) (j : Fin 4) (h : flip j = true) :
    algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) (universalSixthGraphRatio K j) *
      sixthActualAlternateClosureEquiv K flip
        (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) (MvPolynomial.X j)) = 1 := by
  change _ * ReciprocalFrame.closureRingEquiv (universalSixthGraphRatio K) flip (oldUPrincipalVRead K)
      (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K) (Ideal.Quotient.mk _ _) = _
  rw [ReciprocalFrame.closureRingEquiv_mk]
  exact ReciprocalFrame.localizedRead_X_flipped_mul (universalSixthGraphRatio K) flip j h

#print axioms sixthActualAlternate_same_dense_read
#print axioms sixthActualAlternateClosureEquiv
#print axioms sixthActualAlternateClosureEquiv_scalar
#print axioms sixthActualAlternateClosureEquiv_X_keep
#print axioms sixthActualAlternateClosureEquiv_X_flip

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
