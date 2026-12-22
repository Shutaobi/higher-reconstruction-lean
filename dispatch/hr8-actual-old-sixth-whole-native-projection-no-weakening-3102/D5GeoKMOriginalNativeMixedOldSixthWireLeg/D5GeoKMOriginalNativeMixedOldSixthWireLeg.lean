import D5GeoKMOriginalNativeMixedOldCommonPushout
import D5GeoKMUniversalFirstActualReciprocalBaseCoordinates
import HROriginalKMSecondChartOriginalSurface

/-! The old sixth-to-common arrow really reads the same original wire
surface as the old V-to-common arrow. Use the already verified
reciprocal reads on X̂,Ŷ,Ẑ,b₀,…,b₄, not any identification of
schematic closures after completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open W4Universal HROriginalWireBase HROriginalFirstVWireSide
open HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalMixedOldSixthArrow : OldUPrincipal K →+* OldVDenseU K :=
  (exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K)

omit [CharZero K] in
private theorem originalMixedCommon_raw_constant (a : K) :
    firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      firstOriginalVCommon K (MvPolynomial.C (MvPolynomial.C a)) := by
  have hU : firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      exactOldVDenseUCartan K (MvPolynomial.C a) := by
    change exactSixthVToOldVDenseU K
      (universalSixthChartRead K (firstURawToChart K (MvPolynomial.C (MvPolynomial.C a)))) = _
    rw [firstURawToChart_C]
    change exactSixthVToOldVDenseU K (universalSixthBaseRead K (MvPolynomial.C a)) = _
    rw [exactSixthVToOldVDenseU_base, exactOldUBaseToVDenseU, MvPolynomial.eval₂Hom_C]
    rfl
  have hV : firstOriginalVCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      exactOldVDenseUCartan K (MvPolynomial.C a) := by
    change exactOldVDenseURead K (oldVOpen K (firstVRawToOldV K (MvPolynomial.C (MvPolynomial.C a)))) = _
    rw [firstVRawToOldV_C, firstVBaseToOldV, MvPolynomial.eval₂Hom_C]
    rfl
  exact hU.trans hV.symm

private theorem originalMixedCommon_onRawWire (a : Raw K) :
    firstOriginalUCommon K (rawInAmbient K a) = firstOriginalVCommon K (rawInAmbient K a) := by
  have hCoefficient :
      ((firstOriginalUCommon K).comp MvPolynomial.C).comp (coeffInAmbient K) =
        ((firstOriginalVCommon K).comp MvPolynomial.C).comp (coeffInAmbient K) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      have hk : coeffInAmbient K (MvPolynomial.C k) = MvPolynomial.C k :=
        MvPolynomial.eval₂Hom_C _ _ _
      change firstOriginalUCommon K (MvPolynomial.C (coeffInAmbient K (MvPolynomial.C k))) =
        firstOriginalVCommon K (MvPolynomial.C (coeffInAmbient K (MvPolynomial.C k)))
      rw [hk]
      exact originalMixedCommon_raw_constant K k
    · intro j
      cases j with
      | none =>
        have hz : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
        change firstOriginalUCommon K (MvPolynomial.C (coeffInAmbient K (z K))) =
          firstOriginalVCommon K (MvPolynomial.C (coeffInAmbient K (z K)))
        rw [hz]
        exact firstOriginalCommon_Z K
      | some k =>
        have hk : coeffInAmbient K (root K k) = oldURoot K k := MvPolynomial.eval₂Hom_X' _ _ _
        change firstOriginalUCommon K (MvPolynomial.C (coeffInAmbient K (root K k))) =
          firstOriginalVCommon K (MvPolynomial.C (coeffInAmbient K (root K k)))
        rw [hk]
        exact firstOriginalCommon_root K k
  have h : (firstOriginalUCommon K).comp (rawInAmbient K) =
      (firstOriginalVCommon K).comp (rawInAmbient K) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change firstOriginalUCommon K (rawInAmbient K (MvPolynomial.C x)) =
        firstOriginalVCommon K (rawInAmbient K (MvPolynomial.C x))
      rw [rawInAmbient, MvPolynomial.map_C]
      exact DFunLike.congr_fun hCoefficient x
    · intro j
      change firstOriginalUCommon K (rawInAmbient K (MvPolynomial.X j)) =
        firstOriginalVCommon K (rawInAmbient K (MvPolynomial.X j))
      rw [rawInAmbient, MvPolynomial.map_X]
      cases j
      · exact firstOriginalCommon_X K
      · exact firstOriginalCommon_Y K
  exact DFunLike.congr_fun h a

theorem originalMixedOldSixthArrow_surface :
    (originalMixedOldSixthArrow K).comp (originalSixthSurfaceScalar K) =
      originalMixedOldCommonSurfaceArrow (K := K) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  let b : FirstUProduct K := rawInAmbient K a
  have hu : actualFirstUCutEquiv K (uRead K (Ideal.Quotient.mk (EquationIdeal K) a)) = firstURawToChart K b := by
    rw [originalUSurface_mk]
    exact firstUProductCutToChart_read K b
  have hv : actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) a)) = firstVRawToOldV K b := by
    rw [originalVSurface_mk]
    exact firstVProductCutToChart_read K b
  change exactSixthVToOldVDenseU K (universalSixthChartRead K
    (actualFirstUCutEquiv K (uRead K (Ideal.Quotient.mk (EquationIdeal K) a)))) =
      exactOldVDenseURead K (oldVOpen K (actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) a))))
  rw [hu, hv]
  exact originalMixedCommon_onRawWire K a

omit [CharZero K] in
theorem originalMixedOldSixthArrow_ratio :
    originalMixedOldSixthArrow K (oldUPrincipalRead K (oldUCoeff K (oldUV K))) = exactOldVDenseU_V K := by
  change exactSixthVToOldVDenseU K (universalSixthBaseRead K (oldUV K)) = _
  rw [exactSixthVToOldVDenseU_base, exactOldUBaseToVDenseU_V]

#print axioms originalMixedOldSixthArrow_surface
#print axioms originalMixedOldSixthArrow_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
