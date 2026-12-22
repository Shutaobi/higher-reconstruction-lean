import D5GeoKMUniversalSixthActualAlternateToCommon
import D5GeoKMUniversalSixthActualAlternateFrameOpen

/-! The localization of the actual sixth chart in an arbitrary literal
projective frame is either the whole original P_u chart or its actual
reciprocal V-open. The classified ring isomorphisms use the very same
alternate-to-common arrow, preserving every old scalar and marked
projective coordinate. No V is inverted in the zero-exponent case. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance sixthActualAlternateExactLocalization (flip : Fin 4 → Bool) :
    IsLocalization.Away (sixthActualAlternateDenominator K flip) (SixthActualAlternateLocalization K flip) := by
  change IsLocalization.Away (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) flip)
    (Localization.Away (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) flip))
  infer_instance

private theorem sixthAlternate_den_exists_unit (flip : Fin 4 → Bool) :
    ∃ w : (OldUPrincipal K)ˣ, sixthActualAlternateDenominator K flip =
      (oldUBaseToPu K (oldUV K)) ^ sixthActualAlternateVExponent flip * ↑w :=
  ⟨_, sixthActualAlternate_denominator_V_power K flip⟩

private theorem sixthAlternate_den_unit_zero (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip = 0) : IsUnit (sixthActualAlternateDenominator K flip) := by
  obtain ⟨w, hw⟩ := sixthAlternate_den_exists_unit K flip
  rw [hw, h, pow_zero, one_mul]
  exact w.isUnit

private theorem sixthAlternate_V_dvd_den (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip ≠ 0) :
    oldUBaseToPu K (oldUV K) ∣ sixthActualAlternateDenominator K flip := by
  obtain ⟨w, hw⟩ := sixthAlternate_den_exists_unit K flip
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
  refine ⟨(oldUBaseToPu K (oldUV K)) ^ n * ↑w, ?_⟩
  rw [hw, hn, pow_succ', mul_assoc]

private def sixthAlternate_readWhole (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip = 0) :
    SixthActualAlternateLocalization K flip →+* OldUPrincipal K :=
  IsLocalization.Away.lift (S := SixthActualAlternateLocalization K flip) (g := RingHom.id _)
    (sixthActualAlternateDenominator K flip) (sixthAlternate_den_unit_zero K flip h)

private theorem sixthAlternate_readWhole_base (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip = 0) (a : OldUPrincipal K) :
    sixthAlternate_readWhole K flip h
      (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a) = a :=
  IsLocalization.Away.lift_eq (S := SixthActualAlternateLocalization K flip) (g := RingHom.id _)
    (sixthActualAlternateDenominator K flip) (sixthAlternate_den_unit_zero K flip h) a

def sixthActualAlternateWholeEquiv (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip = 0) :
    SixthActualAlternateLocalization K flip ≃+* OldUPrincipal K := by
  let f := sixthAlternate_readWhole K flip h
  let g := algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply RingHom.ext
    intro a
    exact sixthAlternate_readWhole_base K flip h a
  · apply IsLocalization.ringHom_ext (Submonoid.powers (sixthActualAlternateDenominator K flip))
    apply RingHom.ext
    intro a
    change g (f (g a)) = g a
    rw [sixthAlternate_readWhole_base]

theorem sixthActualAlternateWholeEquiv_base (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip = 0) (a : OldUPrincipal K) :
    sixthActualAlternateWholeEquiv K flip h
      (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a) = a :=
  sixthAlternate_readWhole_base K flip h a

theorem sixthActualAlternateWholeEquiv_same_common (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip = 0) :
    (oldUPrincipalVRead K).comp (sixthActualAlternateWholeEquiv K flip h).toRingHom =
      sixthActualAlternateToCommon K flip := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (sixthActualAlternateDenominator K flip))
  apply RingHom.ext
  intro a
  change oldUPrincipalVRead K (sixthActualAlternateWholeEquiv K flip h
    (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a)) =
      sixthActualAlternateToCommon K flip
        (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a)
  rw [sixthActualAlternateWholeEquiv_base, sixthActualAlternateToCommon_base]

private theorem sixthAlternate_V_unit_positive (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip ≠ 0) :
    IsUnit ((algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip))
      (oldUBaseToPu K (oldUV K))) :=
  IsLocalization.Away.isUnit_of_dvd (S := SixthActualAlternateLocalization K flip)
    (sixthActualAlternateDenominator K flip) (sixthAlternate_V_dvd_den K flip h)

private def sixthAlternate_fromCommon (flip : Fin 4 → Bool)
    (h : sixthActualAlternateVExponent flip ≠ 0) :
    OldUPrincipalV K →+* SixthActualAlternateLocalization K flip :=
  IsLocalization.Away.lift (S := OldUPrincipalV K)
    (g := algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)) (oldUBaseToPu K (oldUV K))
    (sixthAlternate_V_unit_positive K flip h)

private theorem sixthAlternate_fromCommon_base (flip : Fin 4 → Bool) (h : sixthActualAlternateVExponent flip ≠ 0)
    (a : OldUPrincipal K) :
    sixthAlternate_fromCommon K flip h (oldUPrincipalVRead K a) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip) a :=
  IsLocalization.Away.lift_eq (S := OldUPrincipalV K)
    (g := algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip))
    (oldUBaseToPu K (oldUV K)) (sixthAlternate_V_unit_positive K flip h) a

def sixthActualAlternateCommonEquiv (flip : Fin 4 → Bool) (h : sixthActualAlternateVExponent flip ≠ 0) :
    SixthActualAlternateLocalization K flip ≃+* OldUPrincipalV K := by
  let a := algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)
  let f := sixthActualAlternateToCommon K flip
  let g := sixthAlternate_fromCommon K flip h
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (oldUBaseToPu K (oldUV K)))
    apply RingHom.ext
    intro x
    change f (g (oldUPrincipalVRead K x)) = oldUPrincipalVRead K x
    change sixthActualAlternateToCommon K flip
      (sixthAlternate_fromCommon K flip h (oldUPrincipalVRead K x)) = oldUPrincipalVRead K x
    rw [sixthAlternate_fromCommon_base, sixthActualAlternateToCommon_base]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (sixthActualAlternateDenominator K flip))
    apply RingHom.ext
    intro x
    change g (f (a x)) = a x
    change sixthAlternate_fromCommon K flip h
      (sixthActualAlternateToCommon K flip (a x)) = a x
    rw [sixthActualAlternateToCommon_base, sixthAlternate_fromCommon_base]

theorem sixthActualAlternateCommonEquiv_same_common (flip : Fin 4 → Bool) (h : sixthActualAlternateVExponent flip ≠ 0) :
    (sixthActualAlternateCommonEquiv K flip h).toRingHom =
      sixthActualAlternateToCommon K flip := rfl

theorem sixthActualAlternateCommonEquiv_ambient (flip : Fin 4 → Bool) (h : sixthActualAlternateVExponent flip ≠ 0)
    (a : MvPolynomial (Fin 4) (OldUPrincipal K)) :
    sixthActualAlternateCommonEquiv K flip h (sixthActualAlternateClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) a)) =
      sixthActualAlternateDenseRead K flip a :=
  sixthActualAlternateToCommon_ambient K flip a

#print axioms sixthActualAlternateWholeEquiv_base
#print axioms sixthActualAlternateWholeEquiv_same_common
#print axioms sixthActualAlternateCommonEquiv
#print axioms sixthActualAlternateCommonEquiv_same_common
#print axioms sixthActualAlternateCommonEquiv_ambient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
