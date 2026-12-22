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
open HROriginalSecondSixthGlue HROriginalSecondPivotCommon HROriginalSecondToFirst HROriginalFirstRefinement
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open HROriginalKMRawGraphPrincipalOpens HROriginalKMRawVNativeLanding
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawVVReverseAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawVVReverseDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawVVReverseActualRawRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

theorem rawV_normalized_product_open (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (x : originalRawFrameClosureSpec K true f) :
    (originalRawVNormalizedSpecIso K f).hom.base x ∈
        PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f J) ↔
      x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f J) := by
  let e := originalWholeRawVNormalizedEquiv K f
  let x₀ : PrimeSpectrum (OriginalRawFrameClosureRing K true f) := x
  have hj : e (rawSameSideDen K true f J) = originalFrameSlotDenominator K f J :=
    originalWholeRawVNormalizedEquiv_slots K f J
  rw [← hj]
  change PrimeSpectrum.comap e.symm.toRingHom x₀ ∈ PrimeSpectrum.basicOpen
      (e (rawSameSideDen K true f J)) ↔ x₀ ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f J)
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change e.symm (e (rawSameSideDen K true f J)) ∉ x₀.asIdeal ↔ rawSameSideDen K true f J ∉ x₀.asIdeal
  rw [e.symm_apply_apply]

theorem rawVV_exact_reverse (f g : Fin 4 → Bool)
    (x : originalRawFrameClosureSpec K true f) (y : originalRawFrameClosureSpec K true g)
    (h : (originalRawVIntoSix K f).base x = (originalRawVIntoSix K g).base y) :
    x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f (originalVFrameDiff f g)) := by
  letI := oldCommonToVAtlas_open K
  letI := oldVDenseUToPu_open K
  let v : vOriginalGlued K ⟶ literalSixChartScheme K :=
    includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  letI : IsOpenImmersion v := includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  have hv : (originalRawVIntoVAtlas K f ≫ v).base x = (originalRawVIntoVAtlas K g ≫ v).base y := h
  rw [Scheme.comp_base_apply, Scheme.comp_base_apply] at hv
  have hh := v.isOpenEmbedding.injective hv
  rw [originalRawVIntoVAtlas, originalRawVIntoVAtlas, Scheme.comp_base_apply, Scheme.comp_base_apply] at hh
  exact (rawV_normalized_product_open K f (originalVFrameDiff f g) x).mp
    (originalVFrames_exact_reverse K f g ((originalRawVNormalizedSpecIso K f).hom.base x)
      ((originalRawVNormalizedSpecIso K g).hom.base y) hh)

#print axioms rawV_normalized_product_open
#print axioms rawVV_exact_reverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVReverseRange
