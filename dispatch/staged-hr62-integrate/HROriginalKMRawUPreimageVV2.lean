import HROriginalKMRawUIntoSix
import HROriginalKMNativePullbackRange

/-! The V part of the native glued target pulls back to the actual
D(V) in every entire original raw U frame. The complementary P_u
piece is checked by its genuine native common graph square. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUPreimageV

open HROriginalFirstRefinement HROriginalSecondSixthGlue OriginalRatioAmbient.HROriginalSecondVAtlasGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued HROriginalKMRawVNativeLanding
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawUVDenseNative
open HROriginalKMRawUCoverNativeOpens HROriginalKMRawUCoverNative HROriginalKMRawUTwoOpenOverlap
open HROriginalKMRestrictNativeOverlap
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

attribute [local instance] oldCommonToVAtlas_open oldVDenseUToPu_open

def sixOriginalVPart : vOriginalGlued K ⟶ literalSixChartScheme K :=
  includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

theorem sixOriginalVPart_open : IsOpenImmersion (sixOriginalVPart K) :=
  includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false

def rawUVToSixVPart : actualRawUVChart K f ⟶ vOriginalGlued K :=
  actualRawUVToV K f ≫ originalRawVIntoVAtlas K f

private theorem rawUVToSixVPart_reads :
    actualRawUVIncl K f ≫ actualRawUIntoSix K f = rawUVToSixVPart K f ≫ sixOriginalVPart K := by
  exact (actualRawUIntoSix_reads K f false).trans (by
    simp only [rawUCoverLanding, actualRawUVLanding, rawUVToSixVPart, sixOriginalVPart, originalRawVIntoSix, Category.assoc])

theorem rawUPu_to_sixVPart_pullback :
    IsPullback (actualRawDenseToUPu K f) (oldCommonToVAtlas K)
      (actualRawUPuLanding K f) (sixOriginalVPart K) := by
  letI := actualRawUPuToSixth_open K f
  have x := exactOverlapRestricted (literalSixChartCommonPullback K).flip
    (actualRawDenseToUPu K f) (oldCommonToVAtlas K) (actualRawUPuToSixth K f) (𝟙 (vOriginalGlued K))
    (actualRawDense_alt_to_sixth K f) (Category.comp_id _)
  simpa only [actualRawUPuLanding, literalSixChartIncl, sixOriginalVPart, Category.id_comp] using x

theorem rawU_sixVPart_range :
    Set.range (actualRawUVIncl K f).base =
      (actualRawUIntoSix K f).base ⁻¹' Set.range (sixOriginalVPart K).base := by
  letI := sixOriginalVPart_open K
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(rawUVToSixVPart K f).base y, ?_⟩
    have h := congrArg (fun k : actualRawUVChart K f ⟶ literalSixChartScheme K => k.base y)
      (rawUVToSixVPart_reads K f).symm
    simpa only [Scheme.comp_base_apply] using h
  · intro hx
    obtain ⟨a, z, hz⟩ := actualRawUCover_jointly K f x
    cases a with
    | false => exact ⟨z, hz⟩
    | true =>
      have h : (actualRawUPuIncl K f).base z = x := hz
      have hp : (actualRawUPuIncl K f ≫ actualRawUIntoSix K f) = actualRawUPuLanding K f :=
        actualRawUIntoSix_reads K f true
      have hmem : (actualRawUPuLanding K f).base z ∈ Set.range (sixOriginalVPart K).base := by
        rw [← hp, Scheme.comp_base_apply, h]
        exact hx
      have hZ : z ∈ Set.range (actualRawDenseToUPu K f).base :=
        (nativePullback_range (rawUPu_to_sixVPart_pullback K f)).symm ▸ hmem
      obtain ⟨y, hy⟩ := hZ
      refine ⟨(actualRawDenseToUV K f).base y, ?_⟩
      rw [← Scheme.comp_base_apply, actualRawDenseToUV_incl, ← actualRawDenseToUPu_incl, Scheme.comp_base_apply, hy]
      exact h

theorem rawU_sixVPart_pullback :
    IsPullback (actualRawUVIncl K f) (rawUVToSixVPart K f) (actualRawUIntoSix K f) (sixOriginalVPart K) := by
  letI := actualRawUVIncl_open K f
  letI := sixOriginalVPart_open K
  exact nativePullback_from_preimage (rawUVToSixVPart_reads K f) (rawU_sixVPart_range K f)

#print axioms rawUPu_to_sixVPart_pullback
#print axioms rawU_sixVPart_range
#print axioms rawU_sixVPart_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUPreimageV
