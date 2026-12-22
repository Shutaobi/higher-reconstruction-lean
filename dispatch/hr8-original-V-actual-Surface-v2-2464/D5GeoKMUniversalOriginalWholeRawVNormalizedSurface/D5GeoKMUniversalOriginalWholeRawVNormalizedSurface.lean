import D5GeoKMUniversalOriginalRawGraphSurfaceRead
import D5GeoKMUniversalOriginalWholeRawVPivotCover
import D5GeoKMUniversalFirstActualVCutEquiv
import D5GeoKMUniversalOriginalVFrameActualOldCommon

/-! The same original lower contraction Surface acts in the raw
v-frame and in the old normalized frame. The independent canonical
old endpoint factors through the actual first original v-wire cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual HROriginalWireBase
universe u
variable (K : Type u) [Field K]

local instance originalVSurfaceAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalNormalizedVFrameSurfaceRead (f : Fin 4 → Bool) :
    HROriginalWireBase.Surface K →+* ActualOriginalVFrameCut K f :=
  ((ActualOriginalVFrameCommon.cutCoeff K f).comp (actualFirstVCutEquiv K).toRingHom).comp (HROriginalWireBase.vRead K)

private def originalNormalizedVFrameSurfaceCoeff (f : Fin 4 → Bool) :
    FirstUProduct K →+* ActualOriginalVFrameCut K f :=
  (ActualOriginalVFrameCommon.cutCoeff K f).comp (firstVRawToOldV K)

private theorem originalNormalizedVFrameSurfaceCoeff_F (f : Fin 4 → Bool) :
    originalNormalizedVFrameSurfaceCoeff K f (firstUProdF K) = 0 := by
  have h : firstVProductCutRead K (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K)
  change ActualOriginalVFrameCommon.cutCoeff K f (firstVRawToOldV K (firstUProdF K)) = 0
  rw [← firstVProductCutToChart_read, h, map_zero, map_zero]

private theorem originalNormalizedVFrameSurface_fromRaw (f : Fin 4 → Bool) :
    originalNormalizedVFrameSurfaceRead K f =
      HROriginalWireBase.readSurface K (originalNormalizedVFrameSurfaceCoeff K f) (originalNormalizedVFrameSurfaceCoeff_F K f) := by
  let e := (ActualOriginalVFrameCommon.cutCoeff K f).comp (actualFirstVCutEquiv K).toRingHom
  change e.comp (readSurface K (firstVProductCutRead K)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K))) = _
  have he : e.comp (firstVProductCutRead K) = originalNormalizedVFrameSurfaceCoeff K f := by
    apply RingHom.ext
    intro a
    change ActualOriginalVFrameCommon.cutCoeff K f (firstVProductCutToChart K (firstVProductCutRead K a)) =
      ActualOriginalVFrameCommon.cutCoeff K f (firstVRawToOldV K a)
    exact congrArg (ActualOriginalVFrameCommon.cutCoeff K f) (firstVProductCutToChart_read K a)
  exact originalRawSurfaceRead_comp_of K (A := FirstVProductCut K) (B := ActualOriginalVFrameCut K f)
    (firstVProductCutRead K) (originalNormalizedVFrameSurfaceCoeff K f) e
    (Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K)) (originalNormalizedVFrameSurfaceCoeff_F K f) he

variable [CharZero K]

private theorem originalWholeRawVNormalized_surfaceCoeff (f : Fin 4 → Bool) :
    (originalWholeRawVNormalizedEquiv K f).toRingHom.comp (originalWholeRawGraphSurfaceCoeff K true f) =
      originalNormalizedVFrameSurfaceCoeff K f := by
  apply RingHom.ext
  intro a
  change originalWholeRawVNormalizedEquiv K f
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.C a)) =
    ActualOriginalVFrameCommon.cutCoeff K f (firstVRawToOldV K a)
  rw [originalWholeRawVNormalizedEquiv_mk, firstVWholeRawFrameNormalizedMap, MvPolynomial.map_C]
  rfl

theorem originalWholeRawVNormalizedSurface_commutes (f : Fin 4 → Bool) :
    (originalWholeRawVNormalizedEquiv K f).toRingHom.comp (originalWholeRawGraphSurfaceRead K true f) =
      originalNormalizedVFrameSurfaceRead K f := by
  rw [originalNormalizedVFrameSurface_fromRaw]
  exact originalRawSurfaceRead_comp_of K (originalWholeRawGraphSurfaceCoeff K true f)
    (originalNormalizedVFrameSurfaceCoeff K f) (originalWholeRawVNormalizedEquiv K f).toRingHom
    (originalWholeRawGraphSurfaceCoeff_F K true f) (originalNormalizedVFrameSurfaceCoeff_F K f)
    (originalWholeRawVNormalized_surfaceCoeff K f)

#print axioms originalNormalizedVFrameSurfaceRead
#print axioms originalWholeRawVNormalizedSurface_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
