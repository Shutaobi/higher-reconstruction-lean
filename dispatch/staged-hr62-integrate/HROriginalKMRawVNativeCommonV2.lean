import HROriginalKMRawVNativeLanding
import HROriginalKMOriginalVFrameSixthNativePair
import HROriginalKMPullbackTransportInv
import D5GeoKMUniversalOriginalWholeRawVNormalizedCommon

/-! The genuine old dense common open in the whole raw v-frame is
the same actual common arrow into the six-chart scheme. This moves
the previously verified native V--sixth pullback along the literal
raw-versus-normalized frame isomorphism. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeCommon

open HROriginalKMRawVNativeLanding HROriginalKMOriginalVFrameCommonNative HROriginalKMOriginalVFrameCommonAtlas
open HROriginalKMOriginalVFrameSixthNativePair HROriginalKMPrincipalRingScheme HROriginalKMPullbackTransportInv
open HROriginalSecondSixthGlue HROriginalSecondToFirst HROriginalSecondPivotCommon HROriginalFirstRefinement
open W4Universal UniversalResidual
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

local instance rawVCommonActualAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawVCommonActualDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawVCommonActualCut (g : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true g) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true g))

theorem originalRawVNormalizedSpecIso_dense :
    originalRawFrameDenseToClosure K true f ≫ (originalRawVNormalizedSpecIso K f).hom =
      frameCommonFromOldVDenseU K f := by
  have h : (originalRawDenseNativeRingRead K true f).comp (originalWholeRawVNormalizedEquiv K f).symm.toRingHom =
      originalWholeRawVNormalizedCommonRead K f := by
    apply RingHom.ext
    intro x
    change originalRawDenseNativeRingRead K true f ((originalWholeRawVNormalizedEquiv K f).symm x) =
      originalWholeRawVNormalizedCommonRead K f x
    rw [← originalWholeRawVNormalizedCommon_commutes K f]
    change originalWholeRawVNormalizedCommonRead K f
      (originalWholeRawVNormalizedEquiv K f ((originalWholeRawVNormalizedEquiv K f).symm x)) = _
    rw [RingEquiv.apply_symm_apply]
  have hs : (originalWholeRawVNormalizedEquiv K f).symm.toCommRingCatIso.hom =
      CommRingCat.ofHom (originalWholeRawVNormalizedEquiv K f).symm.toRingHom := rfl
  simp only [originalRawFrameDenseToClosure, originalRawVNormalizedSpecIso, exactSpecRingEquiv, hs,
    frameCommonFromOldVDenseU, frameCommonFromOldVDenseUIso, framePrincipalCommonIncl,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun k : ActualOriginalVFrameCut K f →+* OldVDenseU K => Spec.map (CommRingCat.ofHom k)) h

theorem originalRawVIntoVAtlas_dense :
    originalRawFrameDenseToClosure K true f ≫ originalRawVIntoVAtlas K f = oldCommonToVAtlas K := by
  unfold originalRawVIntoVAtlas
  rw [← Category.assoc, originalRawVNormalizedSpecIso_dense, frameCommon_reads_same_atlas_arrow]

theorem originalRawVIntoSix_sixth_pair :
    IsPullback (originalRawFrameDenseToClosure K true f) (HROriginalFirstRefinement.oldVDenseUToPu K)
      (originalRawVIntoSix K f) (literalSixChartIncl K none) := by
  refine pullback_transport_from_inverse (originalVFrame_sixth_pullback K f)
    (Iso.refl _) (originalRawVNormalizedSpecIso K f) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using (originalRawVNormalizedSpecIso_dense K f).symm
  · simp
  · rfl
  · simp

#print axioms originalRawVNormalizedSpecIso_dense
#print axioms originalRawVIntoVAtlas_dense
#print axioms originalRawVIntoSix_sixth_pair

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeCommon
