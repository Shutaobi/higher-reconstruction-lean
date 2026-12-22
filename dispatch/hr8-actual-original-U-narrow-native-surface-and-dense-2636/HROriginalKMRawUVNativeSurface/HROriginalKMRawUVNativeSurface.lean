import D5GeoKMUniversalOriginalBareFirstRatioSurface
import HROriginalKMRawUVDenseNative

/-! Exact two actual whole-frame native open legs over the same original
Surface. This is the bare principal reciprocal V/U overlap, not any
renamed residual/projective graph cut with previous inversions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMRawUCoverNativeOpens HROriginalKMRawUVDenseNative W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance actualRawUVSurfaceAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance actualRawUVSurfaceDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance actualRawUVSurfaceWholeRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))
local instance actualRawUVSurfaceFirstOpen : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))
local instance actualRawUVSurfaceUFirstCut (f : Fin 4 → Bool) :
    CommRing (OriginalRawUWholeFirstRatioCut K f) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawUWholeFirstRatioDense K f))
local instance actualRawUVSurfaceVFirstCut (f : Fin 4 → Bool) :
    CommRing (OriginalRawVWholeFirstRatioCut K f) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawVWholeFirstRatioDense K f))

private theorem actualRawUVDenseRead_surface_injective (f : Fin 4 → Bool) :
    Function.Injective (actualRawUVDenseRead K f) :=
  RingHom.kerLift_injective (originalRawUWholeFirstRatioDense K f)

theorem actualRawUVNativeSurface_reads (f : Fin 4 → Bool) :
    (actualRawUVRingRead K f).comp (originalWholeRawGraphSurfaceRead K false f) =
      ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)).comp
        (originalWholeRawGraphSurfaceRead K true f) := by
  let e := originalRawWholeFirstRatioTransition K f
  apply RingHom.ext
  intro a
  apply actualRawUVDenseRead_surface_injective K f
  let x : OriginalRawFrameClosureRing K false f := originalWholeRawGraphSurfaceRead K false f a
  let y : OriginalRawFrameClosureRing K true f := originalWholeRawGraphSurfaceRead K true f a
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
