import HROriginalKMOriginalVFramesReverseRead
import D5GeoKMUniversalOriginalWholeRawVResidualNormalize
import HROriginalKMRawVNativeLanding
import HROriginalKMRawGraphPrincipalOpens

/-! Whole raw V comparison: membership is read on the literal raw
projective ratio product under the real raw-to-normalized chart iso. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVReverseRange

open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalKMOriginalVFramesReverseRead
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameUnion
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
open HROriginalSecondSixthGlue HROriginalSecondPivotCommon HROriginalSecondToFirst
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open HROriginalKMRawGraphPrincipalOpens HROriginalKMRawVNativeLanding
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem rawV_normalized_product_open (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (x : originalRawFrameClosureSpec K true f) :
    (originalRawVNormalizedSpecIso K f).hom.base x ∈
        PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f J) ↔
      x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f J) := by
  let e := originalWholeRawVNormalizedEquiv K f
  have hj : e (rawSameSideDen K true f J) = originalFrameSlotDenominator K f J :=
    originalWholeRawVNormalizedEquiv_slots K f J
  rw [← hj]
  change PrimeSpectrum.comap e.symm.toRingHom x ∈ PrimeSpectrum.basicOpen
      (e (rawSameSideDen K true f J)) ↔ _
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

theorem rawVV_exact_reverse (f g : Fin 4 → Bool)
    (x : originalRawFrameClosureSpec K true f) (y : originalRawFrameClosureSpec K true g)
    (h : (originalRawVIntoSix K f).base x = (originalRawVIntoSix K g).base y) :
    x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f (originalVFrameDiff f g)) := by
  letI := oldCommonToVAtlas_open K
  letI := oldVDenseUToPu_open K
  let v := includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  letI : IsOpenImmersion v := includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  have hh := v.isOpenEmbedding.injective h
  change (originalRawVIntoVAtlas K f).base x = (originalRawVIntoVAtlas K g).base y at hh
  rw [originalRawVIntoVAtlas, originalRawVIntoVAtlas, Scheme.comp_base_apply, Scheme.comp_base_apply] at hh
  exact (rawV_normalized_product_open K f (originalVFrameDiff f g) x).mp
    (originalVFrames_exact_reverse K f g ((originalRawVNormalizedSpecIso K f).hom.base x)
      ((originalRawVNormalizedSpecIso K g).hom.base y) hh)

#print axioms rawV_normalized_product_open
#print axioms rawVV_exact_reverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVReverseRange
