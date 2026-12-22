import HROriginalKMOriginalArcSixthPolynomial
import D5ActualOriginalSixArcOffFieldEval

/-! The specified sixth first-arc principal denominator Pu·H cannot
vanish. The actual common off-section field evaluation of this sixth
chart sends its inverted element to a unit; this identifies the same
first-arc ring, not a specialization of the already completed germ. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)

theorem originalSixthArcPuH_nonzero : originalSixthArcPuH K c ≠ 0 := by
  let t : OriginalSixthArcPolynomialOpen K c →+* K :=
    (originalSixArcOffFieldEval c none).comp (originalArcSixthPolynomialEquiv K c).symm.toRingHom
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := OriginalSixthArcPolynomialOpen K c)
    (originalSixthArcPuH K c)).map t
  intro h
  have hzero : t (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
      (originalSixthArcPuH K c)) = 0 := by
    let e : OriginalSixthArcPolynomial K →+* K :=
      t.comp (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c))
    change e (originalSixthArcPuH K c) = 0
    exact (congrArg e h).trans (map_zero e)
  exact not_isUnit_zero (hzero ▸ hu)

theorem originalArcSixth_isDomain : IsDomain (firstArcTensor c (originalSixSurfaceWhole K none)) := by
  have hp : Submonoid.powers (originalSixthArcPuH K c) ≤ nonZeroDivisors (OriginalSixthArcPolynomial K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalSixthArcPuH_nonzero K c))
  letI : IsDomain (OriginalSixthArcPolynomialOpen K c) := IsLocalization.isDomain_localization hp
  exact (originalArcSixthPolynomialEquiv K c).toMulEquiv.isDomain (OriginalSixthArcPolynomialOpen K c)

#print axioms originalSixthArcPuH_nonzero
#print axioms originalArcSixth_isDomain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
