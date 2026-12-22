import D5GeoKMPublishedCompletedFirstCoeffReciprocalPushout

/-! The canonical completed pushout of the original first reciprocal
is the actual native coefficient overlap equivalence. Compare on the
whole completed base and the literal polynomial generator before
applying localization extensionality. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedCompletedFirstCommon
universe u

private theorem completedFirstCoeff_map_two {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R) (h : a * b = 1) : f a * f b = 1 := by
  rw [← map_mul, h, map_one]

variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem publishedCompletedFirstCoeffReciprocal_gen_mul :
    (publishedCompletedFirstCoeffReciprocal c i).hom.hom (gen (actual c i)) *
      gen (actual c i).rev = 1 := by
  rw [← publishedCompletedVFirstCoeffFromOld_mark c i,
    ← publishedCompletedUFirstCoeffFromOld_mark c i,
    publishedCompletedFirstCoeffReciprocal_old]
  exact completedFirstCoeff_map_two (publishedCompletedUFirstCoeffFromOld c i) _ _
    (publishedOldFirstCoeffReciprocal_reverse_mark_product K)

theorem publishedCompletedFirstCoeffReciprocal_gen :
    (publishedCompletedFirstCoeffReciprocal c i).hom.hom (gen (actual c i)) =
      recipGen (actual c i).rev := by
  have h : recipGen (actual c i).rev * gen (actual c i).rev = 1 := by rw [recip_gen]
  have hu : IsUnit (gen (actual c i).rev) := isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans h)
  apply hu.mul_left_cancel
  calc
    _ = (publishedCompletedFirstCoeffReciprocal c i).hom.hom (gen (actual c i)) *
        gen (actual c i).rev := mul_comm _ _
    _ = 1 := publishedCompletedFirstCoeffReciprocal_gen_mul c i
    _ = gen (actual c i).rev * recipGen (actual c i).rev := ((mul_comm _ _).trans h).symm

theorem publishedCompletedFirstCoeffReciprocal_eq_actual :
    (publishedCompletedFirstCoeffReciprocal c i).hom =
      (actualOverlap c i).toCommRingCatIso.hom := by
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (coord (actual c i)))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change (publishedCompletedFirstCoeffReciprocal c i).hom.hom (coeff (actual c i) a) =
      actualOverlap c i (coeff (actual c i) a)
    have h := publishedCompletedFirstCoeffReciprocal_base c i a
    rw [publishedCompletedVFirstCoeffBase_read, publishedCompletedUFirstCoeffBase_read] at h
    exact h.trans (actualOverlap_coeff c i a).symm
  · change (publishedCompletedFirstCoeffReciprocal c i).hom.hom (gen (actual c i)) =
      actualOverlap c i (gen (actual c i))
    exact (publishedCompletedFirstCoeffReciprocal_gen c i).trans (actualOverlap_gen c i).symm

#print axioms publishedCompletedFirstCoeffReciprocal_gen_mul
#print axioms publishedCompletedFirstCoeffReciprocal_gen
#print axioms publishedCompletedFirstCoeffReciprocal_eq_actual
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
