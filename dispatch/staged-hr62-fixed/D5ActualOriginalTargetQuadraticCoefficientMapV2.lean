import D5ActualOriginalTargetMonicQuotient
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! The actual wire surface, identified with the monic quotient,
receives the original coefficient polynomial algebra. Its exact
mark includes every coefficient and hence all original roots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
universe u
variable (K : Type u) [Field K]

theorem originalTargetQuadratic_degree :
    (originalTargetQuadratic K).degree = (2 : WithBot ℕ) := by
  unfold originalTargetQuadratic
  exact Polynomial.degree_X_pow_add_C (by decide : 0 < (2 : ℕ)) (originalTargetQuadraticConst K)

local instance originalTargetCoefficientsOuterCommRing :
    CommRing (Polynomial (Polynomial (Coeff K))) :=
  @Polynomial.commRing (Polynomial (Coeff K)) (@Polynomial.commRing (Coeff K) inferInstance)

local instance originalTargetCoefficientsQuotCommRing : CommRing (OriginalTargetMonicQuot K) :=
  @Ideal.Quotient.commRing (Polynomial (Polynomial (Coeff K))) (originalTargetCoefficientsOuterCommRing K)
    (OriginalTargetMonicIdeal K)

def originalTargetFromPolynomialCoefficients : Polynomial (Coeff K) →+* Surface K :=
  (originalTargetMonicQuotEquiv K).symm.toRingHom.comp
    ((Ideal.Quotient.mk (OriginalTargetMonicIdeal K)).comp Polynomial.C)

theorem originalTargetFromPolynomialCoefficients_reads_C (a : Coeff K) :
    originalTargetFromPolynomialCoefficients K (Polynomial.C a) =
      Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C a) := by
  apply (originalTargetMonicQuotEquiv K).injective
  change originalTargetMonicQuotEquiv K
      ((originalTargetMonicQuotEquiv K).symm
        (Ideal.Quotient.mk (OriginalTargetMonicIdeal K) (Polynomial.C (Polynomial.C a)))) =
    originalTargetMonicQuotEquiv K (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C a))
  rw [RingEquiv.apply_symm_apply, originalTargetMonicQuotEquiv_coeff]

#print axioms originalTargetQuadratic_degree
#print axioms originalTargetFromPolynomialCoefficients_reads_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
