import HROriginalKMOriginalArcPivotPolynomial
import D5ActualKMUniversalResidualBaseFlat

/-! The genuine original p,q in the actual pivot arc charts are the
two free generators, not just an unspecified abstract polynomial
coordinate system. Reuse the original, same ordered Cartan elimination. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMPivotArcPolynomial
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K]

private def actualArcPivotEliminationRaw (r : Fin 5) : PivotPoly K →+* EFree K :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun
      | none => MvPolynomial.X (.inr false) * MvPolynomial.X (.inr true) - MvPolynomial.X (.inl r)
      | some j => MvPolynomial.X (.inl j)))
    (fun j => MvPolynomial.X (.inr j))

theorem originalResidualElimination_reads_actual_pq (r : Fin 5) (j : Bool) :
    universal_residual_eliminate_U K r (eAtMk K r (MvPolynomial.X j)) =
      MvPolynomial.X (.inr j) := by
  change actualArcPivotEliminationRaw K r (MvPolynomial.X j) = _
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalResidualPolynomialEquiv_reads_actual_pq (r : Fin 5) (j : Bool) :
    originalResidualPolynomialEquiv K r (eAtMk K r (MvPolynomial.X j)) = MvPolynomial.X j := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename (Equiv.sumComm (Fin 5) Bool)
      (universal_residual_eliminate_U K r (eAtMk K r (MvPolynomial.X j)))) = _
  rw [originalResidualElimination_reads_actual_pq, MvPolynomial.rename_X]
  exact MvPolynomial.sumToIter_Xl K Bool (Fin 5) j

variable [CharZero K]
variable (c : K) (r : Fin 5)

def originalArcPivotCoordinate (j : Bool) : firstArcTensor c (originalPivotSurfaceScalar K r) :=
  chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (eAtMk K r (MvPolynomial.X j))

theorem originalArcPivotCoordinate_reads_polynomial (j : Bool) :
    originalArcPivotPolynomialEquiv K c r (originalArcPivotCoordinate K c r j) =
      MvPolynomial.X j := by
  rw [originalArcPivotCoordinate, originalArcPivotPolynomialEquiv_old,
    originalResidualPolynomialEquiv_reads_actual_pq, MvPolynomial.map_X]

theorem originalArcPivotCoordinate_generated (i : K) (hi : i ^ 2 = -1) :
    Function.Surjective (MvPolynomial.eval₂Hom
      ((affineTargetToFirstArc c (originalPivotSurfaceScalar K r) i hi).comp (affineArcFromDisk c))
      (originalArcPivotCoordinate K c r)) := by
  let u := originalArcPivotPolynomialEquiv K c r
  let m : OriginalArcSmoothPolynomial K →+* firstArcTensor c (originalPivotSurfaceScalar K r) :=
    MvPolynomial.eval₂Hom ((affineTargetToFirstArc c (originalPivotSurfaceScalar K r) i hi).comp
      (affineArcFromDisk c)) (originalArcPivotCoordinate K c r)
  have h : u.toRingHom.comp m = RingHom.id (OriginalArcSmoothPolynomial K) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      have hm : m (MvPolynomial.C t) =
          affineTargetToFirstArc c (originalPivotSurfaceScalar K r) i hi (affineArcFromDisk c t) :=
        MvPolynomial.eval₂Hom_C _ _ _
      have hd := DFunLike.congr_fun (affineTargetToFirstArc_reads_disk c
        (originalPivotSurfaceScalar K r) i hi) t
      change u (m (MvPolynomial.C t)) = MvPolynomial.C t
      rw [hm, hd]
      exact originalArcPivotPolynomialEquiv_disk K c r t
    · intro j
      change u (m (MvPolynomial.X j)) = MvPolynomial.X j
      have hj : m (MvPolynomial.X j) = originalArcPivotCoordinate K c r j :=
        MvPolynomial.eval₂Hom_X' _ _ _
      rw [hj]
      exact originalArcPivotCoordinate_reads_polynomial K c r j
  intro y
  refine ⟨u y, u.injective ?_⟩
  exact DFunLike.congr_fun h (u y)

#print axioms originalResidualElimination_reads_actual_pq
#print axioms originalResidualPolynomialEquiv_reads_actual_pq
#print axioms originalArcPivotCoordinate_reads_polynomial
#print axioms originalArcPivotCoordinate_generated
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
