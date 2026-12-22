import D5GeoKMUniversalFirstActualReciprocalBaseCoordinates
import D5GeoKMUniversalFirstFullWireOverlapEquiv
import D5GeoKMUniversalFirstActualULocalizedWireKernel

/-!
Compare the actual old marked reciprocal map with the restriction of
the already verified full first-projective reciprocal map. The map
from the full v reciprocal ring further inverts only the original
P_v and agrees on the original v affine cut. Thus the normalized old
map used by the sixth graph is the same first-graph transition, not
an unrelated dense isomorphism. No graph is recomputed after a
possible non-flat native specialization.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

private def originalOldVOnPVU : OldVChart K →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (oldVOpen K)

private def fullFirstVOnPVU_base : FirstVProductCut K →+* OldVDenseU K :=
  (originalOldVOnPVU K).comp (firstVProductCutToChart K)

private theorem fullFirstVOnPVU_base_ratio :
    fullFirstVOnPVU_base K (fullFirstVRatio K) = exactOldVDenseU_U K := by
  change originalOldVOnPVU K
      (firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C (oldUV K)))) =
    originalOldVOnPVU K (originalOldVU K)
  rw [firstVProductCutToChart_read, firstVRawToOldV_C, firstVBase_read_U]

private theorem fullFirstVOnPVU_base_ratio_unit :
    IsUnit (fullFirstVOnPVU_base K (fullFirstVRatio K)) := by
  rw [fullFirstVOnPVU_base_ratio]
  exact isUnit_of_mul_eq_one _ _ (exactOldVDenseU_UV K)

/-- The actual chart map from C_v[D(U)] to C_v[D(U P_v)], expressed in
the literal first v product-cut presentation. -/
def fullFirstVOnPVU : FullFirstVReciprocal K →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := FullFirstVReciprocal K) (g := fullFirstVOnPVU_base K)
    (fullFirstVRatio K) (fullFirstVOnPVU_base_ratio_unit K)

private theorem fullFirstVOnPVU_read (a : FirstVProductCut K) :
    fullFirstVOnPVU K (fullFirstVRead K a) = fullFirstVOnPVU_base K a :=
  IsLocalization.Away.lift_eq (S := FullFirstVReciprocal K) (g := fullFirstVOnPVU_base K)
    (fullFirstVRatio K) (fullFirstVOnPVU_base_ratio_unit K) a

theorem fullFirstVOnPVU_raw (a : FirstUProduct K) :
    fullFirstVOnPVU K (fullFirstVRawRead K a) = firstOriginalVCommon K a := by
  refine (fullFirstVOnPVU_read K (firstVProductCutRead K a)).trans ?_
  change originalOldVOnPVU K (firstVProductCutToChart K (firstVProductCutRead K a)) =
    originalOldVOnPVU K (firstVRawToOldV K a)
  rw [firstVProductCutToChart_read]

theorem fullFirstVOnPVU_inverse :
    fullFirstVOnPVU K (fullFirstVInverse K) = exactOldVDenseU_V K := by
  have hu : IsUnit (exactOldVDenseU_U K) := isUnit_of_mul_eq_one _ _ (exactOldVDenseU_UV K)
  have h : exactOldVDenseU_U K * fullFirstVOnPVU K (fullFirstVInverse K) = 1 := by
    have hh := congrArg (fullFirstVOnPVU K) (fullFirstV_mul_inverse K)
    change fullFirstVOnPVU K (fullFirstVRead K (fullFirstVRatio K) * fullFirstVInverse K) =
      fullFirstVOnPVU K 1 at hh
    simpa only [map_mul, map_one, fullFirstVOnPVU_read, fullFirstVOnPVU_base_ratio] using hh
  exact hu.mul_left_cancel (h.trans (exactOldVDenseU_UV K).symm)

private theorem firstOriginalCommon_scalar_on_oldPVU (a : K) :
    firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      firstOriginalVCommon K (MvPolynomial.C (MvPolynomial.C a)) := by
  have uSide : firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      exactOldVDenseUCartan K (MvPolynomial.C a) := by
    change exactSixthVToOldVDenseU K
      (universalSixthChartRead K (firstURawToChart K (MvPolynomial.C (MvPolynomial.C a)))) = _
    rw [firstURawToChart_C]
    change exactSixthVToOldVDenseU K (universalSixthBaseRead K (MvPolynomial.C a)) = _
    rw [exactSixthVToOldVDenseU_base]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have vSide : firstOriginalVCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      exactOldVDenseUCartan K (MvPolynomial.C a) := by
    change originalOldVOnPVU K (firstVRawToOldV K (MvPolynomial.C (MvPolynomial.C a))) =
      originalOldVOnPVU K (oldVCoeff K (MvPolynomial.C a))
    rw [firstVRawToOldV_C]
    apply congrArg (originalOldVOnPVU K)
    exact MvPolynomial.eval₂Hom_C _ _ _
  exact uSide.trans vSide.symm

private theorem originalFirstUCommon_ratio_on_oldPVU :
    firstOriginalUCommon K (firstFullWireRatio K) = exactOldVDenseU_V K := by
  change exactSixthVToOldVDenseU K
      (universalSixthChartRead K (firstURawToChart K (MvPolynomial.C (oldUV K)))) = _
  rw [firstURawToChart_C]
  exact (exactSixthVToOldVDenseU_base K (oldUV K)).trans (exactOldUBaseToVDenseU_V K)

private def fullFirstUOnOldPVURaw : FirstUProduct K →+* OldVDenseU K :=
  (fullFirstVOnPVU K).comp ((fullFirstUToV K).comp (fullFirstURawRead K))

/-- The restriction of the full transition to the marked old common
open is the same actual first u map on the entire ambient algebra. -/
theorem fullFirstUOnOldPVU_raw_same :
    fullFirstUOnOldPVURaw K = firstOriginalUCommon K := by
  have hCoeff : (fullFirstUOnOldPVURaw K).comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) =
      (firstOriginalUCommon K).comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change fullFirstVOnPVU K (fullFirstUToV K
        (fullFirstURawRead K (MvPolynomial.C (MvPolynomial.C a)))) = _
      rw [fullFirstUToV_scalar, fullFirstVOnPVU_raw, firstOriginalCommon_scalar_on_oldPVU]
    · intro j
      cases j with
      | v =>
        change fullFirstVOnPVU K (fullFirstUToV K (fullFirstURawRead K (firstFullWireRatio K))) =
          firstOriginalUCommon K (firstFullWireRatio K)
        rw [fullFirstUToV_ratio, fullFirstVOnPVU_inverse, originalFirstUCommon_ratio_on_oldPVU]
      | z =>
        change fullFirstVOnPVU K (fullFirstUToV K (fullFirstURawRead K (MvPolynomial.C (oldUZ K)))) =
          firstOriginalUCommon K (MvPolynomial.C (oldUZ K))
        rw [fullFirstUToV_Z, fullFirstVOnPVU_raw, firstOriginalCommon_Z]
      | root k =>
        change fullFirstVOnPVU K (fullFirstUToV K (fullFirstURawRead K (MvPolynomial.C (oldURoot K k)))) =
          firstOriginalUCommon K (MvPolynomial.C (oldURoot K k))
        rw [fullFirstUToV_root, fullFirstVOnPVU_raw, firstOriginalCommon_root]
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hCoeff a
  · intro j
    change fullFirstVOnPVU K (fullFirstUToV K (fullFirstURawRead K (MvPolynomial.X j))) =
      firstOriginalUCommon K (MvPolynomial.X j)
    rw [fullFirstUToV_X, fullFirstVOnPVU_raw]
    cases j
    · exact (firstOriginalCommon_X K).symm
    · exact (firstOriginalCommon_Y K).symm

def fullFirstUOnOldPVUChart : OldUChart K →+* OldVDenseU K :=
  (fullFirstVOnPVU K).comp
    ((fullFirstUToV K).comp ((fullFirstURead K).comp (oldUChartToFirstUCut K)))

/-- The normalized old map is the actual restricted full first map on
the original C_u, in particular on original A and all original base
coefficients. This is stronger than existence of a dense ring iso. -/
theorem fullFirstUOnOldPVUChart_same :
    fullFirstUOnOldPVUChart K = exactOldUToVDenseU K := by
  ext x
  obtain ⟨a, ha⟩ := firstURawToChart_surjective K x
  rw [← ha]
  have hq : oldUChartToFirstUCut K (firstURawToChart K a) = firstUProductCutRead K a := by
    have h := DFunLike.congr_fun (oldUChartToCut_roundtrip K) (firstUProductCutRead K a)
    change oldUChartToFirstUCut K (firstUProductCutToChart K (firstUProductCutRead K a)) =
      firstUProductCutRead K a at h
    rwa [firstUProductCutToChart_read] at h
  calc
    _ = fullFirstUOnOldPVURaw K a := by
      change fullFirstVOnPVU K (fullFirstUToV K (fullFirstURead K (oldUChartToFirstUCut K
        (firstURawToChart K a)))) = _
      rw [hq]
      rfl
    _ = firstOriginalUCommon K a := DFunLike.congr_fun (fullFirstUOnOldPVU_raw_same K) a
    _ = _ := exactSixthVToOldVDenseU_chart K (firstURawToChart K a)

#print axioms fullFirstVOnPVU_raw
#print axioms fullFirstVOnPVU_inverse
#print axioms fullFirstUOnOldPVU_raw_same
#print axioms fullFirstUOnOldPVUChart_same

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
