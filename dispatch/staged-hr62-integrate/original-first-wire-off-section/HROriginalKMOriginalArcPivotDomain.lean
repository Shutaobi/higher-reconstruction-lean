import HROriginalKMOriginalArcPivotPolynomial
import HROriginalKMSixArcPairPrincipal

/-! The actual first arc pivot chart is a domain by the same
power-series polynomial chart isomorphism. Fix the same tensor
CommRing instance explicitly before transporting the property. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
open GenericDoubleRoot Weyl Singular UniversalResidual
open HROriginalKMOriginalArcChartCompletedRings HROriginalSecondChartOriginalSurface
open HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] (c : K)

local instance actualPivotArcCommRing (r : Fin 5) : CommRing (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
  firstArcTensor_commRing c (originalPivotSurfaceScalar K r)

private theorem arcPivotPolynomial_isDomain (r : Fin 5) : IsDomain (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
  (originalArcPivotPolynomialEquiv K c r).toMulEquiv.isDomain (OriginalArcSmoothPolynomial K)

variable [CharZero K]

theorem originalArcPivot_isDomain (r : Fin 5) : IsDomain (firstArcTensor c (originalSixSurfaceWhole K (some r))) :=
  arcPivotPolynomial_isDomain K c r

#print axioms originalArcPivot_isDomain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
