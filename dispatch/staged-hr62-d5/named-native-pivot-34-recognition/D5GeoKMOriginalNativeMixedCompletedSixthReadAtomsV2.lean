import D5GeoKMOriginalNativeMixedOldSixthWireLeg

/-! On the actual native mixed common ring, the independent old U/Sixth
projection reads the same wire coefficient and reciprocal ratio as the
projection formed after completion. These are the generators of the
whole old U presentation before localizing at its marked Pu. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal HROriginalWireBase HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

omit [CharZero K] in
theorem originalOldUOneVarEquiv_ratio :
    originalOldUOneVarEquiv (K := K) (oldUCoeff K (oldUV K)) = coord (originalUWireSide K) := by
  have ha : actualFirstUCutEquiv K (originalUSurface_ratio K) = oldUCoeff K (oldUV K) :=
    (firstUProductCutToChart_read K (MvPolynomial.C (oldUV K))).trans (firstURawToChart_C K (oldUV K))
  rw [← ha]
  change originalUWirePresentation K ((actualFirstUCutEquiv K).symm
    (actualFirstUCutEquiv K (originalUSurface_ratio K))) = _
  rw [RingEquiv.symm_apply_apply]
  exact originalUWirePresentation_ratio K

theorem originalOldUCompletedRead_ratio :
    originalOldUCompletedRead c i (oldUCoeff K (oldUV K)) = coord (actual c i).rev := by
  change originalUCompletedFromSide c i (originalOldUOneVarEquiv (K := K) (oldUCoeff K (oldUV K))) = _
  rw [originalOldUOneVarEquiv_ratio, originalUCompletedFromSide_X]

omit [CharZero K] in
private theorem originalMixedNativeCommonRead_U :
    originalMixedNativeCommonRead c i (exactOldVDenseU_U K) =
      actualCompletedVNativeMixedRead c i (gen (actual c i)) := by
  change originalMixedNativeCommonRead c i
    (exactOldVDenseURead K (oldVOpen K (oldVCoeff K (MvPolynomial.X none)))) = _
  rw [originalMixedNativeCommonRead_onOld, w4OldNative_read_U]
  rfl

omit [CharZero K] in
theorem originalMixedNativeCommonRead_V :
    originalMixedNativeCommonRead c i (exactOldVDenseU_V K) =
      actualCompletedVNativeMixedRead c i (recipGen (actual c i)) := by
  let a : ActualCompletedVNativeMixed c i := actualCompletedVNativeMixedRead c i (gen (actual c i))
  let b : ActualCompletedVNativeMixed c i := originalMixedNativeCommonRead c i (exactOldVDenseU_V K)
  let x : ActualCompletedVNativeMixed c i := actualCompletedVNativeMixedRead c i (recipGen (actual c i))
  have hb : a * b = 1 := by
    have h := congrArg (originalMixedNativeCommonRead c i) (exactOldVDenseU_UV K)
    rw [map_mul, map_one, originalMixedNativeCommonRead_U] at h
    exact h
  have hx : a * x = 1 := by
    have h := congrArg (actualCompletedVNativeMixedRead c i) (gen_recip (actual c i))
    rw [map_mul, map_one] at h
    exact h
  change b = x
  calc
    b = 1 * b := (one_mul _).symm
    _ = (a * x) * b := by rw [hx]
    _ = x * (a * b) := by ac_rfl
    _ = x := by rw [hb, mul_one]

def originalMixedNativeReadViaSixth : OldUPrincipal K →+* ActualCompletedVNativeMixed c i :=
  (originalMixedNativeCommonRead c i).comp (originalMixedOldSixthArrow K)

def originalMixedNativeReadViaCompletedSixth : OldUPrincipal K →+* ActualCompletedVNativeMixed c i :=
  (actualCompletedNativeMixedReciprocal c i).symm.toRingHom.comp
    ((actualSixthNativeMixedProjection c i).comp (originalSixthCompletedNativeRead c i))

theorem originalMixedSixthBothReads_surface (a : HROriginalWireBase.Surface K) :
    originalMixedNativeReadViaSixth c i (originalSixthSurfaceScalar K a) =
      originalMixedNativeReadViaCompletedSixth c i (originalSixthSurfaceScalar K a) := by
  change originalMixedNativeCommonRead c i (originalMixedOldSixthArrow K (originalSixthSurfaceScalar K a)) =
    (actualCompletedNativeMixedReciprocal c i).symm
      (actualSixthNativeMixedProjection c i (originalSixthCompletedNativeRead c i
        (oldUPrincipalRead K (originalOldUSurfaceArrow (K := K) a))))
  have hu : originalMixedOldSixthArrow K (originalSixthSurfaceScalar K a) =
      originalMixedOldCommonSurfaceArrow (K := K) a :=
    DFunLike.congr_fun (originalMixedOldSixthArrow_surface K) a
  rw [hu, originalSixthCompletedNativeRead_onOld, originalOldUCompletedRead_surface]
  have hw : originalMixedNativeCommonRead c i (originalMixedOldCommonSurfaceArrow (K := K) a) =
      originalMixedNativeCompletedBase c i (wireToActualCompletedTarget c i.1 i.2 a) :=
    congrArg (fun f : CommRingCat.of (HROriginalWireBase.Surface K) ⟶ CommRingCat.of (ActualCompletedVNativeMixed c i) =>
      f.hom a) (originalMixedNativeCommon_isPushout c i).w
  rw [hw]
  change originalMixedNativeCompletedBase c i (wireToActualCompletedTarget c i.1 i.2 a) =
    (actualCompletedNativeMixedReciprocal c i).symm
      (actualSixthNativeMixedProjection c i (originalSixthCompletedBase c i (wireToActualCompletedTarget c i.1 i.2 a)))
  exact ((RingEquiv.symm_apply_eq _).2 (actualCompletedMixedProjection_sameBase c i _).symm).symm

theorem originalMixedSixthBothReads_ratio :
    originalMixedNativeReadViaSixth c i (oldUPrincipalRead K (oldUCoeff K (oldUV K))) =
      originalMixedNativeReadViaCompletedSixth c i (oldUPrincipalRead K (oldUCoeff K (oldUV K))) := by
  change originalMixedNativeCommonRead c i (originalMixedOldSixthArrow K (oldUPrincipalRead K (oldUCoeff K (oldUV K)))) =
    (actualCompletedNativeMixedReciprocal c i).symm
      (actualSixthNativeMixedProjection c i (originalSixthCompletedNativeRead c i
        (oldUPrincipalRead K (oldUCoeff K (oldUV K)))))
  rw [originalMixedOldSixthArrow_ratio, originalMixedNativeCommonRead_V, originalSixthCompletedNativeRead_onOld,
    originalOldUCompletedRead_ratio]
  exact (actualCompletedMixedProjection_sixth_ratio c i).symm

#print axioms originalOldUCompletedRead_ratio
#print axioms originalMixedNativeCommonRead_V
#print axioms originalMixedSixthBothReads_surface
#print axioms originalMixedSixthBothReads_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
