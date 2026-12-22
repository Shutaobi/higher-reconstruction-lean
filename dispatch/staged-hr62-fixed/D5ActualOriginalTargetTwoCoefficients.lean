import D5ActualOriginalTargetQuadraticCoefficientMap
import D5ActualMonicQuadraticTwoCoefficientEquiv
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The same original target (not a different model) with its genuine
coefficient action has the monic two-coordinate linear equivalence.
This internal step transports the explicit 1,X̂ basis through the
actual marked quotient isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

local instance originalTargetTwoCoeffsOuterRing :
    CommRing (Polynomial (Polynomial (Coeff K))) :=
  @Polynomial.commRing (Polynomial (Coeff K)) (@Polynomial.commRing (Coeff K) inferInstance)

local instance originalTargetTwoCoeffsQuotRing : CommRing (OriginalTargetMonicQuot K) :=
  @Ideal.Quotient.commRing (Polynomial (Polynomial (Coeff K))) (originalTargetTwoCoeffsOuterRing K)
    (OriginalTargetMonicIdeal K)

def originalTargetPolynomialCoefficientAlgebra : Algebra (Polynomial (Coeff K)) (Surface K) :=
  (originalTargetFromPolynomialCoefficients K).toAlgebra

def originalTargetMonicCoefficientAlgEquiv :
    letI : Algebra (Polynomial (Coeff K)) (Surface K) := originalTargetPolynomialCoefficientAlgebra K
    Surface K ≃ₐ[Polynomial (Coeff K)] OriginalTargetMonicQuot K := by
  letI : Algebra (Polynomial (Coeff K)) (Surface K) := originalTargetPolynomialCoefficientAlgebra K
  refine { toRingEquiv := originalTargetMonicQuotEquiv K, commutes' := ?_ }
  intro a
  change originalTargetMonicQuotEquiv K
      ((originalTargetMonicQuotEquiv K).symm
        ((Ideal.Quotient.mk (OriginalTargetMonicIdeal K)) (Polynomial.C a))) =
    (Ideal.Quotient.mk (OriginalTargetMonicIdeal K)) (Polynomial.C a)
  exact RingEquiv.apply_symm_apply _ _

def originalTargetTwoCoefficients :
    letI : Algebra (Polynomial (Coeff K)) (Surface K) := originalTargetPolynomialCoefficientAlgebra K
    (Polynomial (Coeff K) × Polynomial (Coeff K)) ≃ₗ[Polynomial (Coeff K)] Surface K := by
  letI : Algebra (Polynomial (Coeff K)) (Surface K) := originalTargetPolynomialCoefficientAlgebra K
  let f := originalTargetQuadratic K
  let E : (Polynomial (Coeff K) × Polynomial (Coeff K)) ≃ₗ[Polynomial (Coeff K)]
      OriginalTargetMonicQuot K :=
    quadTwoMonomialEquiv (f := f) (originalTargetQuadratic_monic K) (originalTargetQuadratic_degree K)
  exact E.trans (originalTargetMonicCoefficientAlgEquiv K).symm.toLinearEquiv

#print axioms originalTargetMonicCoefficientAlgEquiv
#print axioms originalTargetTwoCoefficients
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
