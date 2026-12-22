import D5GeoKMOriginalNativeMixedOldVLocalizations
import D5GeoKMOriginalFirstVCompletedW4Pushout

/-! The actual completed native representative of the original common
ring OldVDenseU over the literal original wire, with native V/Pv then
U identified by the previously checked ordered projection. Both
principal arrows are pasted onto the exact old V base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal W4NativeSpecialization HROriginalFirstVWireSide
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance originalMixedVChartAction :
    DistribMulAction (KMOverlap.VChart c i) (KMOverlap.VChart c i) :=
  (@Semiring.toModule (KMOverlap.VChart c i)
    (Ideal.Quotient.semiring (relations (actual c i)))).toDistribMulAction

def originalMixedOldCommonSurfaceArrow : HROriginalWireBase.Surface K →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp ((oldVOpen K).comp (originalOldVSurfaceArrow (K := K)))

def originalMixedOrderedBase : Local.BaseRing c →+* ActualVNativeMixedByRatio c i :=
  (algebraMap (ActualVNativeByPv c i) (ActualVNativeMixedByRatio c i)).comp
    ((algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i)).comp (vChartScalar c i))

def originalMixedNativeCommonRead : OldVDenseU K →+* ActualCompletedVNativeMixed c i :=
  (actualVNativeMixedOrder c i).toRingHom.comp (originalOldVDenseUNativeOrderedRead c i)

def originalMixedNativeCompletedBase : Local.BaseRing c →+* ActualCompletedVNativeMixed c i :=
  (actualVNativeMixedProjection c i).comp
    ((algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i)).comp (vChartScalar c i))

private theorem originalMixedOldCommonOrdered_isPushout :
    IsPushout (CommRingCat.ofHom (originalMixedOldCommonSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalOldVDenseUNativeOrderedRead c i))
      (CommRingCat.ofHom (originalMixedOrderedBase c i)) :=
  ((originalOldV_w4Native_isPushout c i).paste_horiz (originalOldVDenseNative_isPushout c i)).paste_horiz
    (originalOldVDenseUNativeOrdered_isPushout c i)

theorem originalMixedNativeCommon_isPushout :
    IsPushout (CommRingCat.ofHom (originalMixedOldCommonSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalMixedNativeCommonRead c i))
      (CommRingCat.ofHom (originalMixedNativeCompletedBase c i)) := by
  refine (originalMixedOldCommonOrdered_isPushout c i).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (actualVNativeMixedOrder c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun (actualVNativeMixedProjection_ordered c i)
      (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (vChartScalar c i a))

omit [CharZero K] in
theorem originalMixedNativeCommonRead_onOld (a : OldVChart K) :
    originalMixedNativeCommonRead c i (exactOldVDenseURead K (oldVOpen K a)) =
      actualCompletedVNativeMixedRead c i (actualCompletedVNativeOverlapRead c i (w4OldNative c i a)) := by
  change actualVNativeMixedOrder c i
    (originalOldVDenseUNativeOrderedRead c i (exactOldVDenseURead K (oldVOpen K a))) = _
  rw [originalOldVDenseUNativeOrderedRead_onDense, originalOldVDenseNativeRead_onOld]
  calc
    _ = actualVNativeMixedProjection c i
          (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (w4OldNative c i a)) :=
      DFunLike.congr_fun (actualVNativeMixedProjection_ordered c i)
        (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (w4OldNative c i a))
    _ = _ := actualVNativeMixedProjection_onChart c i (w4OldNative c i a)

#print axioms originalMixedNativeCommon_isPushout
#print axioms originalMixedNativeCommonRead_onOld
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
