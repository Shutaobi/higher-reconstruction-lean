import D5ActualOriginalOldResidualPolynomialDilation
import HROriginalKMOriginalArcPivotPolynomialReads

/-! Return the polynomial dilation to the very same old residual
pivot chart, using the checked old (not post-arc) p,q read. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
universe u
variable (K : Type u) [Field K]

local instance originalOldResidualDilationCartan (r : Fin 5) :
    Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra

def originalOldResidualNativeDilation (s : Kˣ) (r : Fin 5) : EAt K r →+* EAt K r :=
  let e := originalResidualPolynomialEquiv K r
  e.symm.toRingHom.comp ((originalOldResidualPolynomialDilation K s r).comp e.toRingHom)

theorem originalOldResidualNativeDilation_poly (s : Kˣ) (r : Fin 5) (a : EAt K r) :
    originalResidualPolynomialEquiv K r (originalOldResidualNativeDilation K s r a) =
      originalOldResidualPolynomialDilation K s r (originalResidualPolynomialEquiv K r a) :=
  (originalResidualPolynomialEquiv K r).apply_symm_apply _

private theorem originalOldResidualDilation_poly_scalar (r : Fin 5) (b : OriginalResidualBase K) :
    originalResidualPolynomialEquiv K r (originalResidualBScalar K r b) = MvPolynomial.C b :=
  (originalResidualPolynomialEquiv K r).commutes b

theorem originalOldResidualNativeDilation_reads_Cartan (s : Kˣ) (r : Fin 5) (b : OriginalResidualBase K) :
    originalOldResidualNativeDilation K s r (originalResidualBScalar K r b) =
      originalResidualBScalar K r (originalOldCartanDilation K s b) := by
  apply (originalResidualPolynomialEquiv K r).injective
  rw [originalOldResidualNativeDilation_poly, originalOldResidualDilation_poly_scalar,
    originalOldResidualPolynomialDilation_C, originalOldResidualDilation_poly_scalar]

theorem originalOldResidualNativeDilation_product (s : Kˣ) (r : Fin 5) :
    originalOldResidualNativeDilation K s r (pAt K r * qAt K r) =
      originalResidualBScalar K r (MvPolynomial.C (s : K)) * (pAt K r * qAt K r) := by
  have hp : originalResidualPolynomialEquiv K r (pAt K r) = MvPolynomial.X false :=
    originalResidualPolynomialEquiv_reads_PQ K r false
  have hq : originalResidualPolynomialEquiv K r (qAt K r) = MvPolynomial.X true :=
    originalResidualPolynomialEquiv_reads_PQ K r true
  apply (originalResidualPolynomialEquiv K r).injective
  simp only [originalOldResidualNativeDilation_poly, map_mul, hp, hq, originalOldResidualDilation_poly_scalar]
  exact ((originalOldResidualPolynomialDilation K s r).map_mul
    (MvPolynomial.X false) (MvPolynomial.X true)).symm.trans
      (originalOldResidualPolynomialDilation_product K s r)

theorem originalOldResidualNativeDilation_reads_ell (s : Kˣ) (r : Fin 5) :
    originalOldResidualNativeDilation K s r (eAtCoeff K r (ell K r)) =
      originalResidualBScalar K r (MvPolynomial.C (s : K)) * eAtCoeff K r (ell K r) := by
  rw [← universal_residual_pq]
  exact originalOldResidualNativeDilation_product K s r

#print axioms originalOldResidualNativeDilation_poly
#print axioms originalOldResidualNativeDilation_reads_Cartan
#print axioms originalOldResidualNativeDilation_product
#print axioms originalOldResidualNativeDilation_reads_ell
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
