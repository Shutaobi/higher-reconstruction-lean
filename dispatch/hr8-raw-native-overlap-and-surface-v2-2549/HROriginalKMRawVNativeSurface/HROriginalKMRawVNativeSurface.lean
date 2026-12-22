import HROriginalKMRawVNativeLanding
import D5GeoKMUniversalOriginalWholeRawVNormalizedSurface

/-! The literal original whole raw V landing has the original wire
hypersurface projection, not merely the same dense specialization. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeSurface

open HROriginalKMRawVNativeLanding HROriginalKMPrincipalRingScheme HROriginalWireBase RawProjectiveMixedSwitch
open HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondToFirst HROriginalSecondSixthGlue
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance fixedOriginalRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance fixedOriginalRawWholeRing (side : Bool) (frame : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K side frame) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K side frame))


attribute [local instance] oldCommonToVAtlas_open oldVDenseUToPu_open uLeg_open vLeg_open

omit [CharZero K] in
private theorem normalizedVFrame_native_surface (f : Fin 4 → Bool) :
    originalVFrameToOld K f ≫ (oldVCutIso K).hom ≫ (vIntoWire K ≫ toOriginalHypersurface K) =
      exactSpecMap (originalNormalizedVFrameSurfaceRead K f) := by
  change originalVFrameToOld K f ≫ (oldVCutIso K).hom ≫
    (includeChart (uLeg K) (vLeg K) true ≫ toOriginalHypersurface K) = _
  rw [projection_on_v]
  simp only [originalVFrameToOld, oldVCutIso, vProjection, exactSpecMap, ← Spec.map_comp]
  rfl

theorem originalRawVIntoSix_native_surface (f : Fin 4 → Bool) :
    originalRawVIntoSix K f ≫ (literalSixChartToFirst K ≫ toOriginalHypersurface K) =
      exactSpecMap (originalWholeRawGraphSurfaceRead K true f) := by
  have hx :
      includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false ≫ literalSixChartToFirst K =
        vAtlasToFirst K := descend_left _ _ _ _ _
  calc
    _ = (originalRawVIntoVAtlas K f ≫ vAtlasToFirst K) ≫ toOriginalHypersurface K := by
      rw [originalRawVIntoSix, ← Category.assoc (originalRawVIntoVAtlas K f ≫ _),
        Category.assoc (originalRawVIntoVAtlas K f), hx]
    _ = (originalRawVNormalizedSpecIso K f).hom ≫ exactSpecMap (originalNormalizedVFrameSurfaceRead K f) := by
      have h := normalizedVFrame_native_surface K f
      simp only [originalRawVIntoVAtlas, vAtlasToFirst, Category.assoc]
      rw [← Category.assoc (originalVFrameIntoAtlas K f) (vOriginalToOld K), originalVFrameIntoAtlas_over_old K f]
      exact congrArg (fun k => (originalRawVNormalizedSpecIso K f).hom ≫ k)
        (by simpa only [Category.assoc] using h)
    _ = _ := by
      have h : (originalWholeRawVNormalizedEquiv K f).symm.toRingHom.comp (originalNormalizedVFrameSurfaceRead K f) =
          originalWholeRawGraphSurfaceRead K true f := by
        apply RingHom.ext
        intro x
        let e := originalWholeRawVNormalizedEquiv K f
        apply e.injective
        change e (e.symm (originalNormalizedVFrameSurfaceRead K f x)) = e (originalWholeRawGraphSurfaceRead K true f x)
        rw [RingEquiv.apply_symm_apply]
        exact (DFunLike.congr_fun (originalWholeRawVNormalizedSurface_commutes K f) x).symm
      have hs : (originalWholeRawVNormalizedEquiv K f).symm.toCommRingCatIso.hom =
          CommRingCat.ofHom (originalWholeRawVNormalizedEquiv K f).symm.toRingHom := rfl
      simp only [originalRawVNormalizedSpecIso, exactSpecRingEquiv, hs, exactSpecMap,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

#print axioms originalRawVIntoSix_native_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeSurface
