import HROriginalKMOriginalArcPivotPolynomial
import HROriginalKMSixArcPairPrincipal

/-! At the actual original pivot the two chosen generators (p,q)
are exactly the two polynomial variables in the first arc chart.
In particular every such first arc chart is a domain. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
open GenericDoubleRoot Weyl Singular UniversalResidual
open HROriginalKMOriginalArcChartCompletedRings HROriginalSecondChartOriginalSurface
open HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K]

local instance arcPivotReadOldCartan (r : Fin 5) : Algebra (OriginalResidualBase K) (EAt K r) :=
  (originalResidualBScalar K r).toAlgebra

private theorem oldResidualElim_reads_PQ (r : Fin 5) (b : Bool) :
    universal_residual_eliminate_U K r (eAtMk K r (MvPolynomial.X b)) =
      MvPolynomial.X (Sum.inr b) := by
  change MvPolynomial.eval₂Hom _ (fun j : Bool => MvPolynomial.X (Sum.inr j)) (MvPolynomial.X b) = _
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalResidualPolynomialEquiv_reads_PQ (r : Fin 5) (b : Bool) :
    originalResidualPolynomialEquiv K r (eAtMk K r (MvPolynomial.X b)) = MvPolynomial.X b := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename (Equiv.sumComm (Fin 5) Bool)
      (universal_residual_eliminate_U K r (eAtMk K r (MvPolynomial.X b)))) = _
  rw [oldResidualElim_reads_PQ, MvPolynomial.rename_X]
  exact MvPolynomial.sumToIter_Xl K Bool (Fin 5) b

variable (c : K)

theorem originalArcPivotPolynomialEquiv_reads_PQ (r : Fin 5) (b : Bool) :
    originalArcPivotPolynomialEquiv K c r
      (chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (eAtMk K r (MvPolynomial.X b))) =
      MvPolynomial.X b := by
  rw [originalArcPivotPolynomialEquiv_old, originalResidualPolynomialEquiv_reads_PQ, MvPolynomial.map_X]

variable [CharZero K]

theorem originalArcPivot_isDomain (r : Fin 5) : IsDomain (firstArcTensor c (originalSixSurfaceWhole K (some r))) :=
  (originalArcPivotPolynomialEquiv K c r).toMulEquiv.isDomain (OriginalArcSmoothPolynomial K)

#print axioms originalResidualPolynomialEquiv_reads_PQ
#print axioms originalArcPivotPolynomialEquiv_reads_PQ
#print axioms originalArcPivot_isDomain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
