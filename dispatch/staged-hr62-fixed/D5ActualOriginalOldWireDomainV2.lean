import D5ActualQuadraticQuotientDomainOfNorm
import D5ActualOriginalWireQuadraticConstantLeading
import D5ActualQuadraticNormInnerDegree

/-! Domain of the *literal* original Wire ring. The quadratic
relation is the already compared relation on the original Xhat,
and its norm obstruction uses the same Yhat-leading Zhat. No
normality, rationality or geometric replacement is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

theorem originalOldWire_norm_ne_zero (a b : Polynomial (Coeff K)) (hb : b ≠ 0) :
    a ^ 2 + originalTargetQuadraticConst K * b ^ 2 ≠ 0 := by
  let e := originalWireCoeffPolynomialOverCartan K
  have hlead : e (originalTargetQuadraticConst K).leadingCoeff = Polynomial.X :=
    (congrArg e (originalTargetQuadraticConst_leadingCoeff K)).trans
      (originalWireCoeffPolynomialOverCartan_reads_Z K)
  exact quadraticNorm_ne_zero_of_leading_reads_X e _ hlead a b hb

theorem originalOldWire_isDomain : IsDomain (Surface K) := by
  let q : Polynomial (Coeff K) := originalTargetQuadraticConst K
  have h : IsDomain (MonicQuadraticQuot q) :=
    monicQuadraticQuot_isDomain q (originalOldWire_norm_ne_zero K)
  let r : CommRing (Polynomial (Polynomial (Coeff K))) :=
    @Polynomial.commRing (Polynomial (Coeff K)) (@Polynomial.commRing (Coeff K) inferInstance)
  letI : CommRing (OriginalTargetMonicQuot K) :=
    @Ideal.Quotient.commRing (Polynomial (Polynomial (Coeff K))) r (OriginalTargetMonicIdeal K)
  letI : IsDomain (OriginalTargetMonicQuot K) := h
  let E : Surface K ≃+* OriginalTargetMonicQuot K := originalTargetMonicQuotEquiv K
  exact Function.Injective.isDomain E.toRingHom E.injective

#print axioms originalOldWire_norm_ne_zero
#print axioms originalOldWire_isDomain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
