import D5ActualOriginalSixthOffPointWireRead
import HROriginalKMSixArcPairPrincipal
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! One old common field point restricted through the exact original
six-chart comparison. The shared wire scalar is fixed on each chart,
including both original legs of the true mixed overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalWireBase HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalSixOffCommonEval : OldVDenseU K →+* K :=
  (originalCommonOffPuV K).comp (exactReciprocalSixthCommonEquiv K).symm.toRingHom

theorem originalSixOffCommonEval_on_sixth (a : OldUPrincipal K) :
    originalSixOffCommonEval K (exactSixthVToOldVDenseU K (oldUPrincipalVRead K a)) =
      originalCommonOffPu K a := by
  change originalCommonOffPuV K ((exactReciprocalSixthCommonEquiv K).symm
    ((exactReciprocalSixthCommonEquiv K) (oldUPrincipalVRead K a))) = _
  rw [RingEquiv.symm_apply_apply, originalCommonOffPuV_read]

def originalSixOffChartFieldEval : (a : Option (Fin 5)) → originalSixChartRing K a →+* K
  | none => originalCommonOffPu K
  | some r =>
      (originalSixOffCommonEval K).comp (originalSixPairFstRing K (some r) none).hom

theorem originalSixOffChartFieldEval_on_wire (a : Option (Fin 5))
    (x : HROriginalWireBase.Surface K) :
    originalSixOffChartFieldEval K a (originalSixSurfaceWhole K a x) =
      originalCommonOffPu K (originalSixthSurfaceScalar K x) := by
  cases a with
  | none => rfl
  | some r =>
    let y := originalSixthSurfaceScalar K x
    have h := DFunLike.congr_fun (originalSixSurfacePair_snd K (some r) none) x
    change exactSixthVToOldVDenseU K (oldUPrincipalVRead K y) =
      (originalSixPairFstRing K (some r) none).hom (originalSixSurfaceWhole K (some r) x) at h
    change originalSixOffCommonEval K
      ((originalSixPairFstRing K (some r) none).hom (originalSixSurfaceWhole K (some r) x)) =
        originalCommonOffPu K y
    rw [← h, originalSixOffCommonEval_on_sixth]

theorem originalSixOffChartFieldEval_Z (a : Option (Fin 5)) :
    originalSixOffChartFieldEval K a (originalSixSurfaceWhole K a (originalWireZMark K)) = 1 := by
  rw [originalSixOffChartFieldEval_on_wire, originalSixthOffPoint_reads_Z]

theorem originalSixOffChartFieldEval_root (a : Option (Fin 5)) (j : Fin 5) :
    originalSixOffChartFieldEval K a (originalSixSurfaceWhole K a (originalWireRootMark K j)) = 0 := by
  rw [originalSixOffChartFieldEval_on_wire, originalSixthOffPoint_reads_root]

#print axioms originalSixOffCommonEval_on_sixth
#print axioms originalSixOffChartFieldEval_on_wire
#print axioms originalSixOffChartFieldEval_Z
#print axioms originalSixOffChartFieldEval_root
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
