import D5ActualOriginalSixArcOffFieldEval

/-! On every actual first arc chart the literal section deviation
dy reads −1 at the same common off point. This is a precompletion
nonzero witness, not an invalid k-point away from a complete local
closed germ. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalResidualOffWireReads HROriginalKMSixArcPairPrincipal HROriginalWireOffArcReads
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (a : Option (Fin 5))

private theorem originalSixArcOffEval_Z :
    originalSixArcOffFieldEval c a
      (affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi (arcWireZ c)) = 1 := by
  rw [← affineWire_Z_mark_read K c i hi]
  have h := DFunLike.congr_fun
    (affineTargetToFirstArc_reads_wire c (originalSixSurfaceWhole K a) i hi) (originalWireZMark K)
  change affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi
    (wireToAffineArc c i hi (originalWireZMark K)) =
      chartToFirstArcTensor c (originalSixSurfaceWhole K a)
        (originalSixSurfaceWhole K a (originalWireZMark K)) at h
  rw [h]
  exact (DFunLike.congr_fun (originalSixArcOffFieldEval_chart c a)
    (originalSixSurfaceWhole K a (originalWireZMark K))).trans (originalSixOffChartFieldEval_Z K a)

private theorem originalSixArcOffEval_root (j : Fin 5) :
    originalSixArcOffFieldEval c a
      (affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi (arcWireRoot c j)) = 0 := by
  have h := DFunLike.congr_fun
    (affineTargetToFirstArc_reads_disk c (originalSixSurfaceWhole K a) i hi) (diskArc c j)
  change affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi (arcWireRoot c j) =
    diskToFirstArcTensor c (originalSixSurfaceWhole K a) (diskArc c j) at h
  rw [h]
  exact (DFunLike.congr_fun (originalSixArcOffFieldEval_disk c a) (diskArc c j)).trans
    (originalSixOffDiskRoot_zero c j)

theorem originalSixArcOffDy_reads_neg_one :
    originalSixArcOffFieldEval c a
      (affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi (offSectionDy c)) = -1 := by
  rw [arcWire_dy_reads, map_neg, map_add, map_pow, map_neg, map_add, map_pow,
    originalSixArcOffEval_Z c i hi a, originalSixArcOffEval_root c i hi a 0]
  norm_num

theorem originalSixArcOffDy_ne_zero :
    affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi (offSectionDy c) ≠ 0 := by
  intro h
  have hz := originalSixArcOffDy_reads_neg_one c i hi a
  rw [h, map_zero] at hz
  exact (by norm_num : (0 : K) ≠ -1) hz

#print axioms originalSixArcOffDy_reads_neg_one
#print axioms originalSixArcOffDy_ne_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
