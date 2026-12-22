import D5ActualOriginalSixOffFieldPoint
import HROriginalKMOriginalArcTensorPushouts
import HROriginalKMOriginalWireOffRootFactors
import Mathlib.Tactic.NormNum

/-! Perform the actual disk arc evaluation on the same fixed field
point. The left map is constant coefficient on the actual K[[t]], and
agrees over all five original marked Cartan roots with each chart map. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffRootFactors
open HROriginalWireBase HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMOriginalCartanBase
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (a : Option (Fin 5))

omit [CharZero K] in
theorem originalSixOffDiskRoot_zero (j : Fin 5) :
    PowerSeries.constantCoeff (diskArc c j) = 0 := by
  rw [actualDiskRoot_factor, map_mul, map_pow, PowerSeries.constantCoeff_X]
  norm_num

private theorem originalSixOffArcField_natural :
    PowerSeries.constantCoeff.comp (parameter c) =
      (originalSixOffChartFieldEval K a).comp
        ((originalSixSurfaceWhole K a).comp (originalBToSurface K)) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change PowerSeries.constantCoeff (parameter c (MvPolynomial.C k)) =
      originalSixOffChartFieldEval K a (originalSixSurfaceWhole K a (originalBToSurface K (MvPolynomial.C k)))
    have hk : originalBToSurface K (MvPolynomial.C k) =
        Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (MvPolynomial.C k)) := by
      change Ideal.Quotient.mk (EquationIdeal K)
        (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C k))) = _
      rw [MvPolynomial.rename_C]
    rw [parameter_C, PowerSeries.constantCoeff_C, hk, originalSixOffChartFieldEval_on_wire,
      originalSixthOffPoint_reads_constant]
  · intro j
    change PowerSeries.constantCoeff (parameter c (MvPolynomial.X j)) =
      originalSixOffChartFieldEval K a (originalSixSurfaceWhole K a (originalBToSurface K (MvPolynomial.X j)))
    rw [parameter_X, originalSixOffDiskRoot_zero]
    have hr : originalBToSurface K (MvPolynomial.X j) = originalWireRootMark K j := by
      change Ideal.Quotient.mk (EquationIdeal K)
        (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) =
        Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (MvPolynomial.X (some j)))
      rw [MvPolynomial.rename_X]
    rw [hr, originalSixOffChartFieldEval_root]

private theorem originalSixOffArcField_square :
    CommRingCat.ofHom (parameter c) ≫ CommRingCat.ofHom (PowerSeries.constantCoeff : Base K →+* K) =
      CommRingCat.ofHom ((originalSixSurfaceWhole K a).comp (originalBToSurface K)) ≫
        CommRingCat.ofHom (originalSixOffChartFieldEval K a) := by
  apply CommRingCat.hom_ext
  exact originalSixOffArcField_natural c a

def originalSixArcOffFieldEval : firstArcTensor c (originalSixSurfaceWhole K a) →+* K :=
  ((originalChart_arc_ring_pushout c (originalSixSurfaceWhole K a)).desc
    (CommRingCat.ofHom (PowerSeries.constantCoeff : Base K →+* K))
    (CommRingCat.ofHom (originalSixOffChartFieldEval K a))
    (originalSixOffArcField_square c a)).hom

theorem originalSixArcOffFieldEval_disk :
    (originalSixArcOffFieldEval c a).comp (diskToFirstArcTensor c (originalSixSurfaceWhole K a)) =
      PowerSeries.constantCoeff :=
  congrArg (fun v => v.hom)
    ((originalChart_arc_ring_pushout c (originalSixSurfaceWhole K a)).inl_desc
      (CommRingCat.ofHom (PowerSeries.constantCoeff : Base K →+* K))
      (CommRingCat.ofHom (originalSixOffChartFieldEval K a))
      (originalSixOffArcField_square c a))

theorem originalSixArcOffFieldEval_chart :
    (originalSixArcOffFieldEval c a).comp (chartToFirstArcTensor c (originalSixSurfaceWhole K a)) =
      originalSixOffChartFieldEval K a :=
  congrArg (fun v => v.hom)
    ((originalChart_arc_ring_pushout c (originalSixSurfaceWhole K a)).inr_desc
      (CommRingCat.ofHom (PowerSeries.constantCoeff : Base K →+* K))
      (CommRingCat.ofHom (originalSixOffChartFieldEval K a))
      (originalSixOffArcField_square c a))

#print axioms originalSixOffDiskRoot_zero
#print axioms originalSixArcOffFieldEval_disk
#print axioms originalSixArcOffFieldEval_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
