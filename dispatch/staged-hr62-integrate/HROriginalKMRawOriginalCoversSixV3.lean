import HROriginalKMRawUIntoSix
import D5GeoKMUniversalSixthActualOriginalAllFrameReadback

/-! The same 2×16 whole original raw-frame schemes cover the native
six-chart scheme. The v side uses the actual five-pivot cover; the
chosen original u standard frame gives the whole literal sixth chart
on its Pu piece, without inverting V. -/

open AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawOriginalCoversSix

open HROriginalKMRawUIntoSix HROriginalKMRawVNativeLanding HROriginalKMRawUCoverNative HROriginalKMRawUCoverNativeOpens
open HROriginalKMRawULandingPieces HROriginalSecondSixthGlue HROriginalSecondToFirst HROriginalSecondPivotCommon
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued HROriginalFirstRefinement
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] oldCommonToVAtlas_open oldVDenseUToPu_open

theorem actualSixth_standard_alt_den :
    sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip actualSixthStandardFrame) = 1 := by
  change (∏ j : Fin 4, if actualSixthRelativeFrameFlip actualSixthStandardFrame j = true
    then universalSixthGraphRatio K j else (1 : OldUPrincipal K)) = 1
  simp [actualSixthRelativeFrameFlip]

theorem actualRawStandardPuToSixth_surjective : Function.Surjective (actualRawUPuToSixth K actualSixthStandardFrame).base := by
  intro x
  let g := actualSixthRelativeFrameFlip actualSixthStandardFrame
  letI : IsLocalization.Away (sixthActualAlternateDenominator K g) (SixthActualAlternateLocalization K g) := by
    change IsLocalization.Away (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) g)
      (Localization.Away (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) g))
    infer_instance
  have h : Set.range (actualRawUPuToSixth K actualSixthStandardFrame).base =
      ((PrimeSpectrum.basicOpen (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip actualSixthStandardFrame))) :
        Set (PrimeSpectrum (OldUPrincipal K))) :=
    PrimeSpectrum.localization_away_comap_range (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip actualSixthStandardFrame))
      (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip actualSixthStandardFrame))
  have hx : x ∈ Set.range (actualRawUPuToSixth K actualSixthStandardFrame).base := by
    rw [h, actualSixth_standard_alt_den]
    simp
  exact hx

def actualRawFrameIntoSix : (s : Bool) → (f : Fin 4 → Bool) →
    originalRawFrameClosureSpec K s f ⟶ literalSixChartScheme K
  | false, f => actualRawUIntoSix K f
  | true, f => originalRawVIntoSix K f

theorem actualRawFrameIntoSix_open (s : Bool) (f : Fin 4 → Bool) :
    IsOpenImmersion (actualRawFrameIntoSix K s f) := by
  cases s
  · exact actualRawUIntoSix_open K f
  · exact originalRawVIntoSix_open K f

theorem actualRawFrames_jointly_cover (x : literalSixChartScheme K) :
    ∃ (s : Bool) (f : Fin 4 → Bool) (y : originalRawFrameClosureSpec K s f), (actualRawFrameIntoSix K s f).base y = x := by
  obtain ⟨b, y, hy⟩ := charts_cover (oldCommonToVAtlas K) (oldVDenseUToPu K) x
  cases b
  · obtain ⟨f, z, hz⟩ := originalRawVAllFrames_cover K y
    refine ⟨true, f, z, ?_⟩
    change (originalRawVIntoVAtlas K f ≫ includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false).base z = x
    rw [Scheme.comp_base_apply, hz]
    exact hy
  · obtain ⟨z, hz⟩ := actualRawStandardPuToSixth_surjective K y
    refine ⟨false, actualSixthStandardFrame, (actualRawUPuIncl K actualSixthStandardFrame).base z, ?_⟩
    change (actualRawUIntoSix K actualSixthStandardFrame).base
      ((actualRawUCoverIncl K actualSixthStandardFrame true).base z) = x
    rw [← Scheme.comp_base_apply, actualRawUIntoSix_reads]
    change (actualRawUPuToSixth K actualSixthStandardFrame ≫
      includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) true).base z = x
    rw [Scheme.comp_base_apply, hz]
    exact hy

def actualRawFramesCoverSix : Scheme.OpenCover.{0} (literalSixChartScheme K) :=
  Scheme.Cover.mkOfCovers (Bool × (Fin 4 → Bool))
    (fun a => originalRawFrameClosureSpec K a.1 a.2) (fun a => actualRawFrameIntoSix K a.1 a.2)
    (fun x => by
      obtain ⟨s, f, y, h⟩ := actualRawFrames_jointly_cover K x
      exact ⟨(s, f), y, h⟩)
    (fun a => actualRawFrameIntoSix_open K a.1 a.2)

#print axioms actualSixth_standard_alt_den
#print axioms actualRawFrames_jointly_cover
#print axioms actualRawFramesCoverSix

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawOriginalCoversSix
