import HROriginalKMOriginalArcChartCompare
import HROriginalKMSecondChartOriginalSurfaceRing

/-! All five genuine pivot affine charts after the literal arc pullback
are freely polynomial in their pivot pair over the actual power-series
disk. Compare the real first-stage pushouts over the same old Cartan
scalars. No claim that the completed charts are these polynomial rings. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
open GenericDoubleRoot Weyl Singular UniversalResidual
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalCartanBase
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMArcChartCompare HROriginalKMMarkedAffineProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)

local instance oldPivotActualCartanAlgebra (r : Fin 5) : Algebra (OriginalResidualBase K) (EAt K r) :=
  (originalResidualBScalar K r).toAlgebra

abbrev OriginalArcSmoothPolynomial := MvPolynomial Bool (Base K)

omit [CharZero K] in
private theorem oldPivot_polynomial_exact_Cartan (r : Fin 5) :
    (originalResidualPolynomialEquiv K r).toRingEquiv.toRingHom.comp
        ((originalPivotSurfaceScalar K r).comp (originalBToSurface K)) =
      (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) := by
  rw [originalPivotSurfaceScalar_Cartan]
  apply RingHom.ext
  intro b
  exact (originalResidualPolynomialEquiv K r).commutes b

def originalArcPivotPolynomialEquiv (r : Fin 5) :
    firstArcTensor c (originalPivotSurfaceScalar K r) ≃+* OriginalArcSmoothPolynomial K :=
  originalArcComparedRingEquiv c (originalPivotSurfaceScalar K r) MvPolynomial.C
    (originalResidualPolynomialEquiv K r).toRingEquiv (oldPivot_polynomial_exact_Cartan K r)
    MvPolynomial.C (MvPolynomial.map (parameter c)) (freePolynomial_baseChange_isPushout Bool (parameter c)).flip

theorem originalArcPivotPolynomialEquiv_disk (r : Fin 5) (t : Base K) :
    originalArcPivotPolynomialEquiv K c r (diskToFirstArcTensor c (originalPivotSurfaceScalar K r) t) =
      MvPolynomial.C t :=
  originalArcComparedRingEquiv_disk _ _ _ _ _ _ _ _ t

theorem originalArcPivotPolynomialEquiv_old (r : Fin 5) (z : EAt K r) :
    originalArcPivotPolynomialEquiv K c r (chartToFirstArcTensor c (originalPivotSurfaceScalar K r) z) =
      MvPolynomial.map (parameter c) (originalResidualPolynomialEquiv K r z) :=
  originalArcComparedRingEquiv_old _ _ _ _ _ _ _ _ z

#print axioms originalArcPivotPolynomialEquiv
#print axioms originalArcPivotPolynomialEquiv_disk
#print axioms originalArcPivotPolynomialEquiv_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
