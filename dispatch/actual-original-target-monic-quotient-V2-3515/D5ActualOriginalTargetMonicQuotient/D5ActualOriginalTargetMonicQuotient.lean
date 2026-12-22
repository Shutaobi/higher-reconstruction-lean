import D5ActualOriginalTargetQuadratic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Basic

/-! The existing original target Surface, not a second comparison
model, is the quotient by the monic equation in the actual
retained X̂. The equivalence preserves **all** remaining original
polynomial coefficients, including the five marked roots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

local instance originalTargetOuterCommRing : CommRing (Polynomial (Polynomial (Coeff K))) :=
  @Polynomial.commRing (Polynomial (Coeff K)) (@Polynomial.commRing (Coeff K) inferInstance)

local instance originalTargetQuotientNotation :
    HasQuotient (Polynomial (Polynomial (Coeff K))) (Ideal (Polynomial (Polynomial (Coeff K)))) :=
  @Ideal.instHasQuotient (Polynomial (Polynomial (Coeff K))) (originalTargetOuterCommRing K).toRing

abbrev OriginalTargetMonicIdeal :=
  Ideal.span ({originalTargetQuadratic K} : Set (Polynomial (Polynomial (Coeff K))))
abbrev OriginalTargetMonicQuot := Polynomial (Polynomial (Coeff K)) ⧸ OriginalTargetMonicIdeal K

private theorem originalTargetMonic_map_ideal :
    OriginalTargetMonicIdeal K =
      (EquationIdeal K).map (boolTowerEquiv (Coeff K) : Raw K →+* Polynomial (Polynomial (Coeff K))) := by
  let F : Raw K →+* Polynomial (Polynomial (Coeff K)) :=
    (boolTowerEquiv (Coeff K) : Raw K →+* Polynomial (Polynomial (Coeff K)))
  change Ideal.span ({originalTargetQuadratic K} : Set (Polynomial (Polynomial (Coeff K)))) =
    (Ideal.span ({equation K} : Set (Raw K))).map F
  rw [Ideal.map_span, Set.image_singleton]
  have h : F (equation K) = originalTargetQuadratic K :=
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
