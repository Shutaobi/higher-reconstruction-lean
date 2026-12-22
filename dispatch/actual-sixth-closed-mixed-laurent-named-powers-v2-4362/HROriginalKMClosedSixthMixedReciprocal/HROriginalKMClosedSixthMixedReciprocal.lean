import HROriginalKMClosedSixthMixedLaurent
import D5GeoKMUniversalSixthActualFivePivotIntersections
import HROriginalKMActualClosedVNilAnnihilator

/-! On the same closed mixed overlap, the old U and V read as
reciprocal units. Both readings come from the original independent
legs of the old pair. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalFieldFibrePairs HROriginalChartFieldFibre
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings HROriginalKMSixArcPairPrincipal
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

private theorem oldSixthMixed_mark_mul :
    (originalSixPairFstRing K none (some r)).hom (oldUBaseToPu K (oldUV K)) *
      (originalSixPairSndRing K none (some r)).hom (eAtCoeff K r (MvPolynomial.X none)) = 1 := by
  let u : OldVDenseU K := sixthPivotToOldCommonEquiv K r
    (sixthPivotDoubleRead K r (eAtCoeff K r (MvPolynomial.X none)))
  let e := exactReciprocalSixthCommonEquiv K
  have hv : exactSixthVToOldVDenseU K (universalSixthBaseRead K (oldUV K)) = exactOldVDenseU_V K :=
    (exactSixthVToOldVDenseU_base K (oldUV K)).trans (exactOldUBaseToVDenseU_V K)
  have h : e.symm u = universalSixthVReciprocal K :=
    (sixthPivotToSixthCommonEquiv_marked K r (MvPolynomial.X none)).trans (universalOldVCartanToSixth_U K)
  have hu : u = exactOldVDenseU_U K :=
    ((e.apply_symm_apply u).symm.trans (congrArg e h)).trans (exactSixthVToOldVDenseU_reciprocal K)
  change exactSixthVToOldVDenseU K (universalSixthBaseRead K (oldUV K)) * u = 1
  rw [hv, hu, mul_comm]
  exact exactOldVDenseU_UV K

theorem closedSixthMixed_marks_mul :
    originalSixFieldPairFst K c i hi (residue c) none (some r)
      (originalSixFieldPairFstDen K c i hi (residue c) none (some r)) *
      originalSixFieldPairSnd K c i hi (residue c) none (some r) (originalClosedVFibre_v K c i hi r) = 1 := by
  let j := originalChartFieldFibre_oldWireRead c (originalSixSurfacePair K none (some r)) i hi (residue c)
  have h := congrArg j (oldSixthMixed_mark_mul K r)
  change j ((originalSixPairFstRing K none (some r)).hom (oldUBaseToPu K (oldUV K)) *
      (originalSixPairSndRing K none (some r)).hom (eAtCoeff K r (MvPolynomial.X none))) = j 1 at h
  rw [j.map_mul, j.map_one] at h
  have hf := originalChartFieldFibreMap_old c (originalSixSurfaceWhole K none)
    (originalSixSurfacePair K none (some r)) (originalSixPairFstRing K none (some r)).hom rfl i hi (residue c)
    (oldUBaseToPu K (oldUV K))
  have hg := originalChartFieldFibreMap_old c (originalSixSurfaceWhole K (some r))
    (originalSixSurfacePair K none (some r)) (originalSixPairSndRing K none (some r)).hom
    (originalSixSurfacePair_snd K none (some r)) i hi (residue c) (eAtCoeff K r (MvPolynomial.X none))
  change originalSixFieldPairFst K c i hi (residue c) none (some r)
      (originalSixFieldPairFstDen K c i hi (residue c) none (some r)) =
    j ((originalSixPairFstRing K none (some r)).hom (oldUBaseToPu K (oldUV K))) at hf
  change originalSixFieldPairSnd K c i hi (residue c) none (some r) (originalClosedVFibre_v K c i hi r) =
    j ((originalSixPairSndRing K none (some r)).hom (eAtCoeff K r (MvPolynomial.X none))) at hg
  rw [hf, hg]
  exact h

#print axioms closedSixthMixed_marks_mul
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
