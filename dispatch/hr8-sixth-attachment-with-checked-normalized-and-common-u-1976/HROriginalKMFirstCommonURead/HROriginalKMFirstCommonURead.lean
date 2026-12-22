import HROriginalKMFirstNormalizedCommon
import D5GeoKMUniversalFirstActualReciprocalBaseCoordinates

/-!
# The same original raw u coordinates on the actual normalized common open

Compare the full reciprocal arrow (then the actual marked restriction)
with the originally computed sixth-to-v common polynomial read. The ratio
is identified by its inverse equation against the same original U. The
unprimed coordinates, all five roots, and the ground scalars keep their
literal values. Thus the u-side comparison is not an arbitrary dense iso.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open W4Universal

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

def actualCommonFromFullV : FullFirstVReciprocal K →+* OldVDenseU K :=
  (concreteToOldVDenseU K).toRingHom.comp (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K))

def actualCommonRawV : FirstUProduct K →+* OldVDenseU K :=
  (actualCommonFromFullV K).comp (fullFirstVRawRead K)

def actualCommonRawU : FirstUProduct K →+* OldVDenseU K :=
  ((actualCommonFromFullV K).comp (actualFirstFullWireOverlapEquiv K).toRingHom).comp
    (fullFirstURawRead K)

omit [CharZero K] in
theorem actualCommonRawV_read (a : FirstUProduct K) :
    actualCommonRawV K a = firstOriginalVCommon K a := by
  change concreteToOldVDenseU K
    (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K) (fullFirstVRead K (firstVProductCutRead K a))) =
    exactOldVDenseURead K (oldVOpen K (firstVRawToOldV K a))
  rw [concreteToOldVDenseU_read]
  change exactOldVDenseURead K (oldVOpen K
    (firstVProductCutToChart K (firstVProductCutRead K a))) = _
  rw [firstVProductCutToChart_read]

omit [CharZero K] in
private theorem originalCommon_scalar (c : K) :
    firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C c)) =
      firstOriginalVCommon K (MvPolynomial.C (MvPolynomial.C c)) := by
  calc
    _ = exactOldUBaseToVDenseU K (MvPolynomial.C c) := by
      change exactSixthVToOldVDenseU K (universalSixthChartRead K
        (firstURawToChart K (MvPolynomial.C (MvPolynomial.C c)))) = _
      rw [firstURawToChart_C, exactSixthVToOldVDenseU_chart, exactOldUToVDenseU_C]
    _ = exactOldVDenseUCartan K (MvPolynomial.C c) :=
      MvPolynomial.eval₂Hom_C _ _ _
    _ = _ := by
      change exactOldVDenseUCartan K (MvPolynomial.C c) =
        exactOldVDenseURead K (oldVOpen K (firstVRawToOldV K (MvPolynomial.C (MvPolynomial.C c))))
      rw [firstVRawToOldV_C]
      change _ = exactOldVDenseURead K (oldVOpen K
        ((MvPolynomial.eval₂Hom ((oldVCoeff K).comp MvPolynomial.C) _) (MvPolynomial.C c)))
      rw [MvPolynomial.eval₂Hom_C]
      rfl

private theorem actualCommonRawU_ratio :
    actualCommonRawU K (firstFullWireRatio K) =
      firstOriginalUCommon K (firstFullWireRatio K) := by
  have hOld :
      firstOriginalVCommon K (firstFullWireRatio K) * firstOriginalUCommon K (firstFullWireRatio K) =
        1 := firstOriginalCommon_UV K
  have hNew :
      firstOriginalVCommon K (firstFullWireRatio K) * actualCommonRawU K (firstFullWireRatio K) =
        1 := by
    rw [← actualCommonRawV_read]
    change actualCommonFromFullV K (fullFirstVRawRead K (firstFullWireRatio K)) *
      actualCommonFromFullV K (actualFirstFullWireOverlapEquiv K (fullFirstURawRead K
        (firstFullWireRatio K))) = 1
    rw [actualFirstFullWireOverlapEquiv_ratio, ← map_mul]
    have h := congrArg (actualCommonFromFullV K) (fullFirstV_mul_inverse K)
    simpa only [map_one] using h
  have hunit : IsUnit (firstOriginalVCommon K (firstFullWireRatio K)) :=
    isUnit_iff_exists_inv.mpr ⟨_, hOld⟩
  exact hunit.mul_left_cancel (hNew.trans hOld.symm)

theorem actualCommonRawU_is_original :
    actualCommonRawU K = firstOriginalUCommon K := by
  have hC : (actualCommonRawU K).comp MvPolynomial.C =
      (firstOriginalUCommon K).comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change actualCommonFromFullV K (actualFirstFullWireOverlapEquiv K
        (fullFirstURawRead K (MvPolynomial.C (MvPolynomial.C a)))) =
        firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C a))
      rw [actualFirstFullWireOverlapEquiv_scalar]
      exact (actualCommonRawV_read K _).trans (originalCommon_scalar K a).symm
    · intro i
      cases i with
      | v => exact actualCommonRawU_ratio K
      | z =>
        change actualCommonFromFullV K (actualFirstFullWireOverlapEquiv K
          (fullFirstURawRead K (MvPolynomial.C (oldUZ K)))) =
          firstOriginalUCommon K (MvPolynomial.C (oldUZ K))
        rw [actualFirstFullWireOverlapEquiv_Z]
        exact (actualCommonRawV_read K _).trans (firstOriginalCommon_Z K).symm
      | root j =>
        change actualCommonFromFullV K (actualFirstFullWireOverlapEquiv K
          (fullFirstURawRead K (MvPolynomial.C (oldURoot K j)))) =
          firstOriginalUCommon K (MvPolynomial.C (oldURoot K j))
        rw [actualFirstFullWireOverlapEquiv_root]
        exact (actualCommonRawV_read K _).trans (firstOriginalCommon_root K j).symm
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hC a
  · intro j
    change actualCommonFromFullV K (actualFirstFullWireOverlapEquiv K
      (fullFirstURawRead K (MvPolynomial.X j))) = firstOriginalUCommon K (MvPolynomial.X j)
    rw [actualFirstFullWireOverlapEquiv_XY]
    cases j
    · exact (actualCommonRawV_read K _).trans (firstOriginalCommon_X K).symm
    · exact (actualCommonRawV_read K _).trans (firstOriginalCommon_Y K).symm

theorem actualCommonCutU_is_original (t : FirstUProductCut K) :
    actualCommonFromFullV K (actualFirstFullWireOverlapEquiv K (fullFirstURead K t)) =
      exactSixthVToOldVDenseU K (universalSixthChartRead K (actualFirstUCutEquiv K t)) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  have h : actualFirstUCutEquiv K ((Ideal.Quotient.mk (firstUProdWireIdeal K)) a) =
      firstURawToChart K a := firstUProductCutToChart_read K a
  rw [h]
  exact DFunLike.congr_fun (actualCommonRawU_is_original K) a

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

#print axioms actualCommonRawV_read
#print axioms actualCommonRawU_is_original
#print axioms actualCommonCutU_is_original
