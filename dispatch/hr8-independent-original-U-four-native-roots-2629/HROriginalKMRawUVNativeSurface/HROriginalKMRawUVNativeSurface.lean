import D5GeoKMUniversalOriginalBareFirstRatioSurface
import HROriginalKMRawUVDenseNative

/-! Exact two actual whole-frame native open legs over the same original
Surface. This is the bare principal reciprocal V/U overlap, not any
renamed residual/projective graph cut with previous inversions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMRawUCoverNativeOpens HROriginalKMRawUVDenseNative
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualRawUVNativeSurface_reads (f : Fin 4 → Bool) :
    (actualRawUVRingRead K f).comp (originalWholeRawGraphSurfaceRead K false f) =
      ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)).comp
        (originalWholeRawGraphSurfaceRead K true f) := by
  let e := originalRawWholeFirstRatioTransition K f
  apply RingHom.ext
  intro a
  apply RingHom.kerLift_injective (originalRawUWholeFirstRatioDense K f)
  let x := originalWholeRawGraphSurfaceRead K false f a
  let y := originalWholeRawGraphSurfaceRead K true f a
  let q : OriginalRawVWholeFirstRatioCut K f := actualRawVFirstOpenRead K f y
  change actualRawUVDenseRead K f (actualRawUVRingRead K f x) = actualRawUVDenseRead K f (e.symm q)
  have hU := DFunLike.congr_fun (actualRawUVDenseRead_whole K f) x
  have hV := DFunLike.congr_fun (actualRawVFirstDenseRead_whole K f) y
  have h := DFunLike.congr_fun (originalWholeRawDenseSurfaceAgree K f) a
  have hf := DFunLike.congr_fun (actualRawUVDenseRead_flip K f) (e.symm q)
  change actualRawVFirstDenseRead K f (e (e.symm q)) = actualRawUVDenseRead K f (e.symm q) at hf
  rw [RingEquiv.apply_symm_apply] at hf
  exact hU.trans (h.trans (hV.symm.trans hf))

#print axioms actualRawUVNativeSurface_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
