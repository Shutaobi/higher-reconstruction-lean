import HROriginalKMNamedSixFaithfulTarget
import HROriginalKMRawVNativeSurface
import HROriginalKMRawVNativeCommon
import HROriginalKMRawNativeSamePair

/-! Genuine raw V/V overlap arrows agree in the original six scheme.
They have identical faithful dense restrictions and the same original
Surface arrow. The named six actual pair quotients justify extension
before any first ratio or named pivot denominator is inverted. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVNativeGlue

open HROriginalKMSpecAtlasFaithfulAgreement HROriginalKMNamedSixFaithfulTarget HROriginalKMPrincipalRingScheme
open HROriginalKMRawVNativeLanding HROriginalKMRawVNativeCommon HROriginalKMRawVNativeSurface HROriginalKMRawNativeSamePair
open HROriginalSecondSixthGlue HROriginalFirstRefinement UniversalResidual
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
attribute [local instance] oldCommonToVAtlas_open oldVDenseUToPu_open

private def rawVCommonLanding : Spec (CommRingCat.of (OldVDenseU K)) ⟶ literalSixChartScheme K :=
  oldCommonToVAtlas K ≫ includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

private theorem originalWholeRawV_read_common (f : Fin 4 → Bool) :
    originalRawFrameDenseToClosure K true f ≫ originalRawVIntoSix K f = rawVCommonLanding K := by
  rw [originalRawVIntoSix, ← Category.assoc, originalRawVIntoVAtlas_dense]
  rfl

theorem rawVVNativeGlue_agrees (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (h : originalVFrameDiff g f ⊆ J) :
    rawSamePairLeft K true f J ≫ originalRawVIntoSix K f =
      rawSamePairRight K true f g J h ≫ originalRawVIntoSix K g := by
  let p := rawSamePairLeft K true f J ≫ originalRawVIntoSix K f
  let q := rawSamePairRight K true f g J h ≫ originalRawVIntoSix K g
  have hp : p ≫ originalSixWireProjection K = exactSpecMap (originalSameSideGraphSurfaceRead K true f J) := by
    change (rawSamePairLeft K true f J ≫ originalRawVIntoSix K f) ≫
      (literalSixChartToFirst K ≫ HROriginalFirstWire.toOriginalHypersurface K) = _
    rw [Category.assoc, originalRawVIntoSix_native_surface]
    exact rawSamePairSurface_left K true f J
  have hq : q ≫ originalSixWireProjection K = exactSpecMap (originalSameSideGraphSurfaceRead K true f J) := by
    change (rawSamePairRight K true f g J h ≫ originalRawVIntoSix K g) ≫
      (literalSixChartToFirst K ≫ HROriginalFirstWire.toOriginalHypersurface K) = _
    rw [Category.assoc, originalRawVIntoSix_native_surface]
    exact rawSamePairSurface_right K true f g J h
  have hf : rawSamePairDense K true f J ≫ p = rawVCommonLanding K := by
    change rawSamePairDense K true f J ≫ (rawSamePairLeft K true f J ≫ originalRawVIntoSix K f) = _
    rw [← Category.assoc, rawSamePairDense_left, originalWholeRawV_read_common]
  have hg : rawSamePairDense K true f J ≫ q = rawVCommonLanding K := by
    change rawSamePairDense K true f J ≫ (rawSamePairRight K true f g J h ≫ originalRawVIntoSix K g) = _
    rw [← Category.assoc, rawSamePairDense_right, originalWholeRawV_read_common]
  exact affineSource_maps_agree (originalSixPairFaithfulTarget K) p q (hp.trans hq.symm)
    (CommRingCat.ofHom (rawSamePairDenseRing K true f J)) (rawSamePairDenseRing_injective K true f J) (hf.trans hg.symm)

#print axioms rawVVNativeGlue_agrees

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVNativeGlue
