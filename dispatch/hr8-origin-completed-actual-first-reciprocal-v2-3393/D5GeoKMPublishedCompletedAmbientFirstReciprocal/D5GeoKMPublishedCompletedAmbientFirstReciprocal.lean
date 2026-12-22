import D5GeoKMOriginalPolynomialCoefficientEquiv
import D5GeoKMOriginalCompletedNativeMixedPuPvMarks

/-! The first ratio change in the smaller actual product ambient.
This only inverts the designated first U/V coordinates. It does not
invert Pᵥ, Pᵤ, or any of the independent four residual coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.HROriginalPolynomialCoefficientEquiv
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev PublishedCompletedAmbientFirstV := MvPolynomial (Fin 4) (Overlap (KMOverlap.actual c i))
abbrev PublishedCompletedAmbientFirstU := MvPolynomial (Fin 4) (Overlap (KMOverlap.actual c i).rev)

def publishedCompletedAmbientFirstReciprocal :
    PublishedCompletedAmbientFirstV c i ≃+* PublishedCompletedAmbientFirstU c i :=
  polynomialCoefficientEquiv (Fin 4) (actualOverlap c i)

theorem publishedCompletedAmbientFirstReciprocal_slot (j : Fin 4) :
    publishedCompletedAmbientFirstReciprocal c i (MvPolynomial.X j) = MvPolynomial.X j :=
  polynomialCoefficientEquiv_X (Fin 4) (actualOverlap c i) j

theorem publishedCompletedAmbientFirstReciprocal_inverse_slot (j : Fin 4) :
    (publishedCompletedAmbientFirstReciprocal c i).symm (MvPolynomial.X j) = MvPolynomial.X j :=
  polynomialCoefficientEquiv_inv_X (Fin 4) (actualOverlap c i) j

theorem publishedCompletedAmbientFirstReciprocal_base (a : Local.BaseRing c) :
    publishedCompletedAmbientFirstReciprocal c i (MvPolynomial.C (coeff (actual c i) a)) =
      MvPolynomial.C (coeff (actual c i).rev a) := by
  rw [publishedCompletedAmbientFirstReciprocal, polynomialCoefficientEquiv_C, actualOverlap_coeff]

theorem publishedCompletedAmbientFirstReciprocal_gen :
    publishedCompletedAmbientFirstReciprocal c i (MvPolynomial.C (gen (actual c i))) =
      MvPolynomial.C (recipGen (actual c i).rev) := by
  rw [publishedCompletedAmbientFirstReciprocal, polynomialCoefficientEquiv_C, actualOverlap_gen]

theorem publishedCompletedAmbientFirstReciprocal_gen_mul :
    publishedCompletedAmbientFirstReciprocal c i (MvPolynomial.C (gen (actual c i))) *
      MvPolynomial.C (gen (actual c i).rev) = 1 := by
  rw [publishedCompletedAmbientFirstReciprocal_gen, ← map_mul, recip_gen, map_one]

#print axioms publishedCompletedAmbientFirstReciprocal_slot
#print axioms publishedCompletedAmbientFirstReciprocal_inverse_slot
#print axioms publishedCompletedAmbientFirstReciprocal_base
#print axioms publishedCompletedAmbientFirstReciprocal_gen
#print axioms publishedCompletedAmbientFirstReciprocal_gen_mul
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
