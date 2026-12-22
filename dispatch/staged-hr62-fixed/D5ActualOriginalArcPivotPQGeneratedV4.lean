import HROriginalKMOriginalArcPivotPolynomialReads

/-! The genuine original p,q in the actual pivot arc charts are the
two free generators, not just an unspecified abstract polynomial
coordinate system. Reuse the original, same ordered Cartan elimination. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMPivotArcPolynomial
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (r : Fin 5)

def originalArcPivotCoordinate (j : Bool) : firstArcTensor c (originalPivotSurfaceScalar K r) :=
  chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (eAtMk K r (MvPolynomial.X j))

omit [CharZero K] in
theorem originalArcPivotCoordinate_reads_polynomial (j : Bool) :
    originalArcPivotPolynomialEquiv K c r (originalArcPivotCoordinate K c r j) =
      MvPolynomial.X j := by
  exact originalArcPivotPolynomialEquiv_reads_PQ K c r j

omit [CharZero K] in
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
      have hd : affineTargetToFirstArc c (originalPivotSurfaceScalar K r) i hi (affineArcFromDisk c t) =
          diskToFirstArcTensor c (originalPivotSurfaceScalar K r) t :=
        DFunLike.congr_fun (affineTargetToFirstArc_reads_disk c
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

#print axioms originalArcPivotCoordinate_reads_polynomial
#print axioms originalArcPivotCoordinate_generated
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
