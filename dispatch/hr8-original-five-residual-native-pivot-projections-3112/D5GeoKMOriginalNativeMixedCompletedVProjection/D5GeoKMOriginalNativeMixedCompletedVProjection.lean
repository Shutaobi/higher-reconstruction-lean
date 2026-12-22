import D5GeoKMOriginalNativeMixedOldCommonPushout
import D5GeoKMUniversalSixthActualFivePivotIntersections
import D5GeoKMUniversalResidualNativeCategoricalPushout
import D5GeoKMOriginalFiveCompletedResidualPushout

/-! Every literal native V pivot projects to the same completed original
mixed common ring. Its original projection and its native old V base
are read separately, including the marked p and q. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstVWireSide
open HigherReconstruction.D5Contact.Formal.Geometry
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

local instance nativeMixedResidualTargetRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

def originalMixedPivotOldRead (K : Type u) [Field K] [CharZero K] (r : Fin 5) : EAt K r →+* OldVDenseU K :=
  (sixthPivotToOldCommonEquiv K r).toRingHom.comp (sixthPivotDoubleRead K r)

theorem originalMixedPivotOldRead_dense (a : EAt K r) :
    originalMixedPivotOldRead K r a = exactOldVDenseURead K (residualDenseSigma K r a) := by
  change sixthPivotToOldCommonEquiv K r (sixthPivotFromDenseRead K r (residualOpen K r a)) = _
  rw [sixthPivotToOldCommonEquiv_read]
  exact congrArg (exactOldVDenseURead K) (residualDenseToOld_read K r a)

private theorem residualDenseSigma_fromOriginalOldV :
    (residualDenseSigma K r).comp (oldToResidual K r) = oldVOpen K := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualDenseSigma K r (oldToResidual K r (oldVCoeff K a)) = gCoeff K a
    rw [oldToResidual_C, residualDenseSigma_C]
  · intro j
    cases j
    · change residualDenseSigma K r (oldToResidual K r (oldVX K)) = gX K
      rw [oldToResidual_X, residualDenseSigma_oldX]
    · change residualDenseSigma K r (oldToResidual K r (oldVY K)) = gY K
      rw [oldToResidual_Y, residualDenseSigma_oldY]

theorem originalMixedPivotOldRead_onV (a : OldVChart K) :
    originalMixedPivotOldRead K r (oldToResidual K r a) = exactOldVDenseURead K (oldVOpen K a) := by
  rw [originalMixedPivotOldRead_dense]
  exact congrArg (exactOldVDenseURead K) (DFunLike.congr_fun (residualDenseSigma_fromOriginalOldV r) a)

def actualMixedNativeVBaseRead : KMOverlap.VChart c i →+* ActualCompletedVNativeMixed c i :=
  (actualCompletedVNativeMixedRead c i).comp (actualCompletedVNativeOverlapRead c i)

private theorem actualMixedNativePivot_square :
    CommRingCat.ofHom (oldToResidual K r) ≫
        CommRingCat.ofHom ((originalMixedNativeCommonRead c i).comp (originalMixedPivotOldRead K r)) =
      CommRingCat.ofHom (w4OldNative c i) ≫ CommRingCat.ofHom (actualMixedNativeVBaseRead c i) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change originalMixedNativeCommonRead c i (originalMixedPivotOldRead K r (oldToResidual K r a)) =
    actualMixedNativeVBaseRead c i (w4OldNative c i a)
  rw [originalMixedPivotOldRead_onV]
  exact originalMixedNativeCommonRead_onOld c i a

def actualMixedNativePivotRead : NativePivotAt c i r →+* ActualCompletedVNativeMixed c i :=
  ((nativeAtIsPushoutCommRingCat c i r).desc
    (CommRingCat.ofHom ((originalMixedNativeCommonRead c i).comp (originalMixedPivotOldRead K r)))
    (CommRingCat.ofHom (actualMixedNativeVBaseRead c i)) (actualMixedNativePivot_square c i r)).hom

theorem actualMixedNativePivotRead_old (a : EAt K r) :
    actualMixedNativePivotRead c i r (residualNative c i r a) =
      originalMixedNativeCommonRead c i (originalMixedPivotOldRead K r a) :=
  congrArg (fun h : CommRingCat.of (EAt K r) ⟶ CommRingCat.of (ActualCompletedVNativeMixed c i) => h.hom a)
    ((nativeAtIsPushoutCommRingCat c i r).inl_desc _ _ (actualMixedNativePivot_square c i r))

theorem actualMixedNativePivotRead_vChart (a : KMOverlap.VChart c i) :
    actualMixedNativePivotRead c i r (nativeAtCoeff c i r a) = actualMixedNativeVBaseRead c i a :=
  congrArg (fun h : CommRingCat.of (KMOverlap.VChart c i) ⟶ CommRingCat.of (ActualCompletedVNativeMixed c i) =>
    h.hom a) ((nativeAtIsPushoutCommRingCat c i r).inr_desc _ _ (actualMixedNativePivot_square c i r))

theorem actualMixedNativePivotRead_completed :
    (actualMixedNativePivotRead c i r).comp (originalFiveCompletedBase c i r) =
      originalMixedNativeCompletedBase c i := by
  apply RingHom.ext
  intro a
  change actualMixedNativePivotRead c i r (nativeAtCoeff c i r (vChartScalar c i a)) =
    actualVNativeMixedProjection c i (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (vChartScalar c i a))
  rw [actualMixedNativePivotRead_vChart, actualVNativeMixedProjection_onChart]
  rfl

theorem actualMixedNativePivotRead_p :
    actualMixedNativePivotRead c i r (nativeAtP c i r) =
      originalMixedNativeCommonRead c i (exactOldVDenseURead K (oldDensePAt K r)) := by
  rw [← residualNative_P, actualMixedNativePivotRead_old, originalMixedPivotOldRead_dense, residualDenseSigma_P]

theorem actualMixedNativePivotRead_q :
    actualMixedNativePivotRead c i r (nativeAtQ c i r) =
      originalMixedNativeCommonRead c i (exactOldVDenseURead K (oldDenseQAt K r)) := by
  rw [← residualNative_Q, actualMixedNativePivotRead_old, originalMixedPivotOldRead_dense, residualDenseSigma_Q]

#print axioms originalMixedPivotOldRead_onV
#print axioms actualMixedNativePivotRead_old
#print axioms actualMixedNativePivotRead_vChart
#print axioms actualMixedNativePivotRead_completed
#print axioms actualMixedNativePivotRead_p
#print axioms actualMixedNativePivotRead_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
