import HROriginalKMRawUVDenseNative
import HROriginalKMOpenIntersection
import D5GeoKMUniversalOriginalWholeRawUSixthDenseCompare

/-! The same original fixed dense graph is the exact native
intersection of D(V) and D(Pu) in every whole raw u-frame.
Its map via the sixth alternate chart uses the verified same ring read. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUTwoOpenOverlap

open HROriginalKMPrincipalRingScheme HROriginalKMRawUCoverNativeOpens HROriginalKMRawUVDenseNative
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

def actualRawUPuDenseRead : SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) →+* OldVDenseU K :=
  (exactReciprocalSixthCommonEquiv K).toRingHom.comp
    ((actualSixthAlternateVOpenEquiv K (actualSixthRelativeFrameFlip f)).toRingHom.comp
      (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
        (ActualSixthAlternateVOpen K (actualSixthRelativeFrameFlip f))))

def actualRawDenseToUPu : Spec (CommRingCat.of (OldVDenseU K)) ⟶ actualRawUPuChart K f :=
  exactSpecMap (actualRawUPuDenseRead K f)

theorem actualRawDenseToUPu_incl :
    actualRawDenseToUPu K f ≫ actualRawUPuIncl K f = originalRawFrameDenseToClosure K false f := by
  have h : (actualRawUPuDenseRead K f).comp (originalWholeRawUSixthPuRead K f) =
      originalRawDenseNativeRingRead K false f :=
    originalWholeRawUSixthVOpen_dense K f
  simp only [actualRawDenseToUPu, actualRawUPuIncl, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  rfl

theorem actualRawDenseDen_as_product :
    originalRawDenseNativeDen K false f = actualRawUVmark K f * originalWholeRawUSixthPuMark K f := by
  change ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)) =
    (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (originalRawWholeFirstRatio K)) *
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (firstURawWholePuDen K))
  unfold wholeOriginalURawDenseScalar originalRawWholeFirstRatio firstFullWireRatio firstURawWholePuDen
  simp only [map_mul]
  rw [mul_comm]

theorem actualRawUVPu_nativeOverlap :
    IsPullback (actualRawDenseToUV K f) (actualRawDenseToUPu K f) (actualRawUVIncl K f) (actualRawUPuIncl K f) := by
  letI := actualRawUVIncl_open K f
  letI := actualRawUPuIncl_open K f
  letI : IsOpenImmersion (actualRawDenseToUV K f ≫ actualRawUVIncl K f) := by
    rw [actualRawDenseToUV_incl]
    exact originalRawFrameDense_open K false f
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range _ _ _ _
    ((actualRawDenseToUV_incl K f).trans (actualRawDenseToUPu_incl K f).symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range (actualRawDenseToUV K f ≫ actualRawUVIncl K f).base =
    Set.range (actualRawUVIncl K f).base ∩ Set.range (actualRawUPuIncl K f).base
  rw [actualRawDenseToUV_incl, originalRawFrameDense_range, actualRawUVIncl_range, actualRawUPuIncl_range,
    actualRawDenseDen_as_product, PrimeSpectrum.basicOpen_mul]
  rfl

#print axioms actualRawDenseToUPu_incl
#print axioms actualRawDenseDen_as_product
#print axioms actualRawUVPu_nativeOverlap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUTwoOpenOverlap
