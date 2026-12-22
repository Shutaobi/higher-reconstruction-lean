import D5ActualOriginalTargetQuadratic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The existing original target Surface, not a second comparison
model, is the quotient by the monic equation in the actual
retained X̂. The equivalence preserves **all** remaining original
polynomial coefficients, including the five marked roots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

abbrev OriginalTargetMonicIdeal :=
  Ideal.span ({originalTargetQuadratic K} : Set (Polynomial (Polynomial (Coeff K))))
abbrev OriginalTargetMonicQuot := Polynomial (Polynomial (Coeff K)) ⧸ OriginalTargetMonicIdeal K

private theorem originalTargetMonic_map_ideal :
    OriginalTargetMonicIdeal K =
      (EquationIdeal K).map (boolTowerEquiv (Coeff K) : Raw K →+* Polynomial (Polynomial (Coeff K))) := by
  change Ideal.span ({originalTargetQuadratic K} : Set (Polynomial (Polynomial (Coeff K)))) =
    (Ideal.span ({equation K} : Set (Raw K))).map _
  rw [Ideal.map_span, Set.image_singleton]
  have h : boolTowerEquiv (Coeff K) (equation K) = originalTargetQuadratic K :=
    originalTargetQuadratic_reads_equation K
  rw [h]

def originalTargetMonicQuotEquiv : Surface K ≃+* OriginalTargetMonicQuot K :=
  Ideal.quotientEquiv (EquationIdeal K) (OriginalTargetMonicIdeal K)
    (boolTowerEquiv (Coeff K)) (originalTargetMonic_map_ideal K)

theorem originalTargetMonicQuotEquiv_mk (a : Raw K) :
    originalTargetMonicQuotEquiv K ((Ideal.Quotient.mk (EquationIdeal K)) a) =
      (Ideal.Quotient.mk (OriginalTargetMonicIdeal K)) (boolTowerForward (Coeff K) a) :=
  Ideal.quotientEquiv_mk (EquationIdeal K) (OriginalTargetMonicIdeal K)
    (boolTowerEquiv (Coeff K)) (originalTargetMonic_map_ideal K) a

theorem originalTargetMonicQuotEquiv_coeff (a : Coeff K) :
    originalTargetMonicQuotEquiv K ((Ideal.Quotient.mk (EquationIdeal K)) (MvPolynomial.C a)) =
      (Ideal.Quotient.mk (OriginalTargetMonicIdeal K)) (Polynomial.C (Polynomial.C a)) := by
  rw [originalTargetMonicQuotEquiv_mk, boolTowerForward_C]

#print axioms originalTargetMonicQuotEquiv
#print axioms originalTargetMonicQuotEquiv_mk
#print axioms originalTargetMonicQuotEquiv_coeff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
