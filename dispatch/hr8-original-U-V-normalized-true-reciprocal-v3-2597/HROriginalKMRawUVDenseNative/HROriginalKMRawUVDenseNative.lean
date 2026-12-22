import HROriginalKMRawUCoverNativeOpens
import D5GeoKMUniversalOriginalRawFrameActualDenseSpecOpen

/-! The actual dense scheme maps to the genuine first-ratio opens of
the whole raw u and v frames. The two maps agree after the original
reciprocal frame switch, including all graph coordinates. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVDenseNative

open HROriginalKMPrincipalRingScheme HROriginalKMRawUCoverNativeOpens W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

local instance rawUVDenseExactWholeAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUVDenseExactDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawUVDenseExactWholeClosureRing (s : Bool) (g : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s g) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s g))
local instance rawUVDenseExactFirstOpenRing : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))
local instance rawUVDenseExactUFirstCutRing (g : Fin 4 → Bool) :
    CommRing (OriginalRawUWholeFirstRatioCut K g) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawUWholeFirstRatioDense K g))
local instance rawUVDenseExactVFirstCutRing (g : Fin 4 → Bool) :
    CommRing (OriginalRawVWholeFirstRatioCut K g) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawVWholeFirstRatioDense K g))

def actualRawUVDenseRead : OriginalRawUWholeFirstRatioCut K f →+* OldVDenseU K :=
  (originalRawUWholeFirstRatioDense K f).kerLift

def actualRawVFirstDenseRead : OriginalRawVWholeFirstRatioCut K f →+* OldVDenseU K :=
  (originalRawVWholeFirstRatioDense K f).kerLift

private theorem actualRawUVRingRead_mk (x : FirstOriginalReciprocalRawFour K) :
    actualRawUVRingRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x) =
      Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K f)) (originalRawWholeFirstRatioRead K x) := by
  change (originalRawUWholeFirstRatioCutEquiv K f).symm
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (actualRawUVmark K f))
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x)) = _
  apply (originalRawUWholeFirstRatioCutEquiv K f).injective
  rw [RingEquiv.apply_symm_apply]
  exact (originalRawUWholeFirstRatioCutEquiv_mk K f x).symm

private theorem actualRawVFirstOpenRead_mk (x : FirstOriginalReciprocalRawFour K) :
    actualRawVFirstOpenRead K f (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) x) =
      Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K f)) (originalRawWholeFirstRatioRead K x) := by
  change (originalRawVWholeFirstRatioCutEquiv K f).symm
    (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (actualRawVFirstOpenMark K f))
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) x)) = _
  apply (originalRawVWholeFirstRatioCutEquiv K f).injective
  rw [RingEquiv.apply_symm_apply]
  exact (originalRawVWholeFirstRatioCutEquiv_mk K f x).symm

theorem actualRawUVDenseRead_whole :
    (actualRawUVDenseRead K f).comp (actualRawUVRingRead K f) = originalRawDenseNativeRingRead K false f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change actualRawUVDenseRead K f
      (actualRawUVRingRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x)) =
    firstOriginalUFrameCommon_read K f x
  rw [actualRawUVRingRead_mk]
  exact DFunLike.congr_fun (originalRawUWholeFirstRatioDense_factor K f) x

theorem actualRawVFirstDenseRead_whole :
    (actualRawVFirstDenseRead K f).comp (actualRawVFirstOpenRead K f) = originalRawDenseNativeRingRead K true f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change actualRawVFirstDenseRead K f
      (actualRawVFirstOpenRead K f (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) x)) =
    firstOriginalVFrameCommon_read K f x
  rw [actualRawVFirstOpenRead_mk]
  exact DFunLike.congr_fun (originalRawVWholeFirstRatioDense_factor K f) x

theorem actualRawUVDenseRead_flip :
    (actualRawVFirstDenseRead K f).comp (originalRawWholeFirstRatioTransition K f).toRingHom = actualRawUVDenseRead K f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change actualRawVFirstDenseRead K f (originalRawWholeFirstRatioTransition K f
    (Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K f)) x)) =
      originalRawUWholeFirstRatioDense K f x
  rw [originalRawWholeFirstRatioTransition_mk]
  exact DFunLike.congr_fun (originalRawWholeFirstRatioFlip_same_read K f) x

def actualRawDenseToUV : Spec (CommRingCat.of (OldVDenseU K)) ⟶ actualRawUVChart K f :=
  exactSpecMap (actualRawUVDenseRead K f)

theorem actualRawDenseToUV_incl :
    actualRawDenseToUV K f ≫ actualRawUVIncl K f = originalRawFrameDenseToClosure K false f := by
  simp only [actualRawDenseToUV, actualRawUVIncl, originalRawFrameDenseToClosure,
    exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, actualRawUVDenseRead_whole]
  rfl

theorem actualRawDenseToUV_toV :
    actualRawDenseToUV K f ≫ actualRawUVToV K f = originalRawFrameDenseToClosure K true f := by
  have hh : (actualRawUVDenseRead K f).comp (originalRawWholeFirstRatioTransition K f).symm.toRingHom =
      actualRawVFirstDenseRead K f := by
    apply RingHom.ext
    intro y
    change actualRawUVDenseRead K f ((originalRawWholeFirstRatioTransition K f).symm y) =
      actualRawVFirstDenseRead K f y
    rw [← actualRawUVDenseRead_flip K f]
    change actualRawVFirstDenseRead K f
      (originalRawWholeFirstRatioTransition K f ((originalRawWholeFirstRatioTransition K f).symm y)) = _
    rw [RingEquiv.apply_symm_apply]
  have hs : (originalRawWholeFirstRatioTransition K f).symm.toCommRingCatIso.hom =
      CommRingCat.ofHom (originalRawWholeFirstRatioTransition K f).symm.toRingHom := rfl
  have hcomp : (actualRawUVDenseRead K f).comp
      ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)) =
        originalRawDenseNativeRingRead K true f := by
    rw [← RingHom.comp_assoc, hh, actualRawVFirstDenseRead_whole]
  simp only [actualRawDenseToUV, actualRawUVToV, exactSpecMap, exactSpecRingEquiv, originalRawFrameDenseToClosure,
    hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g : OriginalRawFrameClosureRing K true f →+* OldVDenseU K =>
    Spec.map (CommRingCat.ofHom g)) hcomp

#print axioms actualRawUVDenseRead_whole
#print axioms actualRawVFirstDenseRead_whole
#print axioms actualRawUVDenseRead_flip
#print axioms actualRawDenseToUV_incl
#print axioms actualRawDenseToUV_toV

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVDenseNative
